import Frankl.CertificateConvolution
import Frankl.CertificateLanePacking
import Frankl.CertificatePackedSound

/-! Carry-free convolution checks the signed minimizing corner of a feature box. -/
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

namespace Frankl.Certificate

structure CornerWeights where
  lowerMask : ℕ
  upperMask : ℕ
  positive : ℕ
  negative : ℕ

def CornerWeights.Valid (w : CornerWeights) (c : ℕ) : Prop :=
  w.positive = packReverse (fun i => (signedAt c i.val).toNat) ∧
  w.negative = packReverse (fun i => (-(signedAt c i.val)).toNat) ∧
  ∀ i : Fin 11,
    extractLane32 w.lowerMask i.val = (if 0 ≤ signedAt c i.val then 4294967295 else 0) ∧
    extractLane32 w.upperMask i.val = (if 0 ≤ signedAt c i.val then 0 else 4294967295) ∧
    (signedAt c i.val).toNat < 2^64 ∧ (-(signedAt c i.val)).toNat < 2^64

instance (w : CornerWeights) (c : ℕ) : Decidable (w.Valid c) := by
  unfold CornerWeights.Valid
  infer_instance

private def middleDigit (n : ℕ) := (n >>> 1280) &&& 340282366920938463463374607431768211455

private theorem middleDigit_eq (n : ℕ) : middleDigit n = (n / laneBase^10) % laneBase := by
  change (n >>> 1280) &&& (2^128-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rfl

def CornerWeights.sum (w : CornerWeights) (row : ℕ) : ℤ :=
  let selected := (row &&& w.lowerMask) ||| ((row >>> 352) &&& w.upperMask)
  let x := expandLanes selected
  (middleDigit (w.positive*x):ℤ) - (middleDigit (w.negative*x):ℤ)

private theorem extract_and (a b i : ℕ) :
    extractLane32 (a &&& b) i = extractLane32 a i &&& extractLane32 b i := by
  unfold extractLane32
  rw [Nat.shiftRight_and_distrib]
  ac_nf

private theorem selected_lane (w : CornerWeights) (c r : ℕ) (hw : w.Valid c) (i : Fin 11) :
    extractLane32 ((r &&& w.lowerMask) ||| ((r >>> 352) &&& w.upperMask)) i.val =
      if 0 ≤ signedAt c i.val then unsignedAt r i.val else unsignedAt (r >>> 352) i.val := by
  have hor (a b : ℕ) : extractLane32 (a ||| b) i.val = extractLane32 a i.val ||| extractLane32 b i.val := by
    simp only [extractLane32,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]
  rw [hor,extract_and,extract_and,(hw.2.2 i).1,(hw.2.2 i).2.1]
  split <;> simp_all [extractLane32,unsignedAt,Nat.and_assoc]

theorem CornerWeights.sum_eq (w : CornerWeights) (c r : ℕ) (hw : w.Valid c) :
    w.sum r = packedRowSum c r := by
  let s := fun i : Fin 11 => signedAt c i.val
  let x := fun i : Fin 11 => if 0 ≤ s i then unsignedAt r i.val else unsignedAt (r >>> 352) i.val
  have hx (i : Fin 11) : x i < 2^32 := by
    dsimp only [x]
    split <;> exact extractLane32_lt _ _
  let selected := (r &&& w.lowerMask) ||| ((r >>> 352) &&& w.upperMask)
  have he : expandLanes selected = packForward x := by
    rw [expandLanes_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [show extractLane32 selected i.val = x i from selected_lane w c r hw i]
    rfl
  have hp := packed_middle (fun i => (s i).toNat) x (fun i => (hw.2.2 i).2.2.1) hx
  have hn := packed_middle (fun i => (-s i).toNat) x (fun i => (hw.2.2 i).2.2.2) hx
  change (middleDigit (w.positive * expandLanes selected):ℤ) -
      (middleDigit (w.negative * expandLanes selected):ℤ) = _
  rw [he,middleDigit_eq,middleDigit_eq,hw.1,hw.2.1,hp,hn,packedRowSum,packedCornerSum_eq]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←sub_mul,show ((s i).toNat:ℤ)-((-s i).toNat:ℤ)=s i by omega]
  dsimp only [x,s]
  split <;> rfl


private def checkOne (w : CornerWeights) (data : ℕ) (bound : ℤ) (left last : ℕ) : Bool :=
  let row := data &&& ((1 <<< 768)-1)
  decide (recordFirst row = left ∧ recordEnd row = last ∧ left < last ∧ bound ≤ w.sum row)

/-- Verify the adjoining endpoints and corner inequality recursively without
materializing the list of rows. The fuel only limits the tree depth. -/
def checkCornerTree : ℕ → ℕ → CornerWeights → ℕ → ℤ → ℕ → ℕ → Bool
  | _, 0, _, _, _, lo, hi => decide (lo=hi)
  | _, 1, w, data, bound, lo, hi => checkOne w data bound lo hi
  | 0, _+2, _, _, _, _, _ => false
  | fuel+1, n+2, w, data, bound, lo, hi =>
      let k := (n+2)/2
      let width := 768*k
      let upper := data >>> width
      let middle := recordFirst upper
      decide (middle ≤ hi) &&
        checkCornerTree fuel k w (data &&& ((1 <<< width)-1)) bound lo middle &&
        checkCornerTree fuel (n+2-k) w upper bound middle hi

private theorem coverFrom_append {a b : List ℕ} {c left mid last : ℕ} {bound : ℤ}
    (hm : mid ≤ last) (ha : CoverFrom mid c bound left a) (hb : CoverFrom last c bound mid b) :
    CoverFrom last c bound left (a++b) := by
  induction a generalizing left with
  | nil => change left=mid at ha; simpa [ha] using hb
  | cons r rs ih =>
    rcases ha with ⟨hs,hlt,he,hv,ht⟩
    exact ⟨hs,hlt,he.trans hm,hv,ih ht⟩

private theorem checkCornerTree_sound (w : CornerWeights) {c : ℕ} (hw : w.Valid c)
    {fuel n data lo hi : ℕ} {bound : ℤ} (h : checkCornerTree fuel n w data bound lo hi=true) :
    CoverFrom hi c bound lo (packedRecords 768 n data) := by
  cases n with
  | zero => simpa [checkCornerTree,packedRecords,CoverFrom] using h
  | succ n =>
    cases n with
    | zero =>
      have hc : checkOne w data bound lo hi = true := by cases fuel <;> exact h
      unfold checkOne at hc
      have H := of_decide_eq_true hc
      change (recordFirst _ = lo ∧ recordEnd _ = hi ∧ lo < hi ∧ bound ≤ w.sum _) at H
      rw [show (1:ℕ) <<< 768 = 2^768 by decide] at H
      obtain ⟨hs,he,hh,hv⟩ := H
      change CoverFrom hi c bound lo (packedRecords 768 1 data)
      rw [packedRecords]
      exact ⟨hs,he ▸ hh,he.le,(w.sum_eq c _ hw) ▸ hv,he⟩
    | succ n =>
      cases fuel with
      | zero => simp [checkCornerTree] at h
      | succ fuel =>
        simp only [checkCornerTree,Bool.and_eq_true_iff,decide_eq_true_eq] at h
        rw [packedRecords]
        apply coverFrom_append h.1.1
        · apply checkCornerTree_sound w hw (fuel:=fuel)
          simpa only [Nat.shiftLeft_eq,one_mul] using h.1.2
        · exact checkCornerTree_sound w hw h.2
termination_by fuel

theorem fast_cover_sound (w : CornerWeights) {c rows data : ℕ} {bound : ℤ} (hw : w.Valid c)
    (h : checkCornerTree 18 rows w data bound 0 153600=true) : PackedCoverAccepted rows c data bound :=
  checkCornerTree_sound w hw h

end Frankl.Certificate
