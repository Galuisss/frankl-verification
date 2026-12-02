import Frankl.CertificateComponentCheck
import Frankl.CertificateLateBoxes

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Real Finset
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times
noncomputable section

/-- The common mean cancels in a difference of potential candidates. -/
def lateDifferenceBox (a b : ℚ) (H HC S : Box) (j k : ℕ) : Box :=
  let (p,F,d) := potentialRat j
  let (q,G,e) := potentialRat k
  let c := (a+b)/2
  let offset := -F+G+d*p-e*q
  let direct := point (p-q) ⊠ H ⊟ point (d-e) ⊠ endpoints a b ⊞ point offset
  let center := if 0<a ∧ b<1 then
    (point (p-q) ⊠ HC ⊟ point (d-e) ⊠ point c ⊞ point offset) ⊞
      (endpoints a b ⊟ point c) ⊠ (point (p-q) ⊠ S ⊟ point (d-e)) else none
  direct.both center

private theorem difference_identity (j k : ℕ) (x : ℝ) :
    lateNode j x-lateNode k x =
      (potentialX j-potentialX k)*binEntropy x-(potentialK j-potentialK k)*x+
      (-potentialF j+potentialF k+potentialK j*potentialX j-potentialK k*potentialX k) := by
  unfold lateNode; ring

theorem lateDifferenceBox_sound {a b : ℚ} {x : ℝ}
    (hx : Encloses a b x) {H HC S : Box}
    (hh : H.Holds (binEntropy x))
    (hc : HC.Holds (binEntropy (((a+b)/2:ℚ):ℝ)))
    (hS : ∀ t ∈ Set.Icc (a:ℝ) b, S.Holds (logSlope t)) (j k : ℕ) :
    (lateDifferenceBox a b H HC S j k).Holds (lateNode j x-lateNode k x) := by
  let p := (potentialRat j).1-(potentialRat k).1
  let d := (potentialRat j).2.2-(potentialRat k).2.2
  let off := -(potentialRat j).2.1+(potentialRat k).2.1+
    (potentialRat j).2.2*(potentialRat j).1-(potentialRat k).2.2*(potentialRat k).1
  have hp : (p:ℝ)=potentialX j-potentialX k := by simp [p]
  have hd : (d:ℝ)=potentialK j-potentialK k := by simp [d]
  have ho : (off:ℝ) = -potentialF j+potentialF k+potentialK j*potentialX j-potentialK k*potentialX k := by
    simp [off]
  unfold lateDifferenceBox
  dsimp only
  apply Holds.both
  · have H := (((holds_point p).times hh).minus ((holds_point d).times (holds_endpoints hx))).plus (holds_point off)
    simpa only [difference_identity,hp,hd,ho] using H
  · split_ifs with h
    · let c := (a+b)/2
      have ha : (0:ℝ)<a := by exact_mod_cast h.1
      have hb : (b:ℝ)<1 := by exact_mod_cast h.2
      have hcm : (c:ℝ) ∈ Set.Icc (a:ℝ) b := by
        dsimp [c]; push_cast; constructor <;> linarith [hx.1,hx.2]
      let f := fun t : ℝ => (p:ℝ)*binEntropy t-(d:ℝ)*t+(off:ℝ)
      have hder (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) :
          HasDerivAt f ((p:ℝ)*logSlope t-(d:ℝ)) t := by
        convert (((hasDerivAt_binEntropy (ha.trans_le ht.1).ne' (ht.2.trans_lt hb).ne).const_mul
          (p:ℝ)).sub ((hasDerivAt_id t).const_mul (d:ℝ))).add_const (off:ℝ) using 1 <;>
          (try funext t) <;> (try simp only [f,Pi.sub_apply,Pi.add_apply,id_eq,logSlope]) <;> ring
      obtain ⟨t,ht,he⟩ := centered_formula hcm hx hder
      have Hid : lateNode j x-lateNode k x = f x := by
        simp only [difference_identity,f,hp,hd,ho]
      rw [Hid,he]
      have H := ((((holds_point p).times hc).minus ((holds_point d).times (holds_point c))).plus
        (holds_point off)).plus (((holds_endpoints hx).minus (holds_point c)).times
          (((holds_point p).times (hS t ht)).minus (holds_point d)))
      exact H
    · trivial

structure LateInputs where
  H : Box
  HC : Box
  S : Box

def checkLateInputs (C : LateInputs) (s : ℕ) : Bool :=
  let a := (s:ℚ)/200
  let b := ((s:ℚ)+1)/200
  sameBox C.H (endpoints a b).entropy.nonneg &&
  sameBox C.HC (point ((a+b)/2)).entropy.nonneg &&
  sameBox C.S (slopeBox (endpoints a b))

def LateInputs.Valid (C : LateInputs) (s : ℕ) : Prop :=
  let a := (s:ℚ)/200
  let b := ((s:ℚ)+1)/200
  C.H=(endpoints a b).entropy.nonneg ∧
  C.HC=(point ((a+b)/2)).entropy.nonneg ∧
  C.S=slopeBox (endpoints a b)

theorem checkLateInputs_sound {C : LateInputs} {s : ℕ} (h : checkLateInputs C s=true) : C.Valid s := by
  simp only [checkLateInputs,Bool.and_eq_true_iff] at h
  exact ⟨sameBox_eq h.1.1,sameBox_eq h.1.2,sameBox_eq h.2⟩

def dominatesOnSpan (C : LateInputs) (s j k : ℕ) : Bool :=
  (lateDifferenceBox ((s:ℚ)/200) (((s:ℚ)+1)/200) C.H C.HC C.S j k).zeroOrGreater

theorem dominatesOnSpan_sound {C : LateInputs} {s j k : ℕ} (hv : C.Valid s) (hs : s<200)
    (h : dominatesOnSpan C s j k=true) {x : ℝ}
    (hx : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200) : lateNode k x ≤ lateNode j x := by
  let a : ℚ := (s:ℚ)/200
  let b : ℚ := ((s:ℚ)+1)/200
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : b≤1 := by dsimp [b]; rw [div_le_one (by norm_num)]; exact_mod_cast (show s+1≤200 by omega)
  have hx' : Encloses a b x := by simpa only [Encloses,a,b,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one] using hx
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha
  have hb' : (b:ℝ)≤1 := by exact_mod_cast hb
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨ha'.trans hx'.1,hx'.2.trans hb'⟩
  have hcm : (((a+b)/2:ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    push_cast
    constructor <;> linarith [ha',hb',hx'.1,hx'.2]
  have H := lateDifferenceBox_sound hx'
    (H := C.H) (HC := C.HC) (S := C.S)
    (by rw [hv.1]; exact ((holds_endpoints hx').entropy hu).nonneg (binEntropy_nonneg hu.1 hu.2))
    (by rw [hv.2.1]; exact ((holds_point ((a+b)/2)).entropy hcm).nonneg (binEntropy_nonneg hcm.1 hcm.2))
    (fun t ht => by rw [hv.2.2]; exact slopeBox_sound (holds_endpoints ht)) j k
  have Hnon := Box.of_nonneg_check H h
  linarith


/-- Every candidate is dominated by a member of a small active list. -/
def checkActive (C : LateInputs) (s : ℕ) (active : List ℕ) : Bool :=
  decide (0<active.length) && active.all (fun k => decide (k<39)) &&
    (List.finRange 39).all (fun j => active.any (fun k => dominatesOnSpan C s j k))

structure ActiveValid (s : ℕ) (active : List ℕ) : Prop where
  length_pos : 0<active.length
  indices : ∀ k∈active, k<39
  dominates : ∀ j : Fin 39, ∃ k∈active, ∀ x : ℝ,
    (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200 → lateNode k x ≤ lateNode j x

theorem checkActive_sound {C : LateInputs} {s : ℕ} {active : List ℕ}
    (hv : C.Valid s) (hs : s<200) (h : checkActive C s active=true) : ActiveValid s active := by
  simp only [checkActive,Bool.and_eq_true_iff] at h
  refine ⟨of_decide_eq_true h.1.1,?_,?_⟩
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 k hk)
  · intro j
    obtain ⟨k,hk,hdom⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 j (List.mem_finRange j))
    exact ⟨k,hk,fun _ hx => dominatesOnSpan_sound hv hs hdom hx⟩


theorem active_min_eq {s : ℕ} {active : List ℕ} (hv : ActiveValid s active)
    {x : ℝ} (hx : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200) :
    (range active.length).inf' ⟨0,mem_range.mpr hv.length_pos⟩ (fun j => lateNode active[j]! x) = latePotential x := by
  apply le_antisymm
  · unfold latePotential
    apply le_inf'
    intro j _
    obtain ⟨k,hk,hdom⟩ := hv.dominates j
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hk
    have hget : active[i]! = k := by simpa only [getElem!_pos active i hi] using hei
    calc
      _ ≤ lateNode active[i]! x := inf'_le _ (mem_range.mpr hi)
      _ = lateNode k x := by rw [hget]
      _ ≤ lateNode j x := hdom x hx
  · apply le_inf'
    intro i hi
    have hi' := mem_range.mp hi
    have hm : active[i]! ∈ active := by
      rw [getElem!_pos active i hi']
      exact List.getElem_mem hi'
    exact late_le_nodes ⟨active[i]!,hv.indices _ hm⟩ x

theorem activeLateBox_sound {s : ℕ} {active : List ℕ} (hv : ActiveValid s active)
    {a b : ℚ} {x : ℝ} (hx : Encloses a b x)
    (hspan : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200)
    {H : Box} (hh : H.Holds (binEntropy x)) :
    (activeLateBox active a b (endpoints a b) H (point ((a+b)/2)).entropy.nonneg
      (slopeBox (endpoints a b))).Holds (latePotential x) := by
  have hf (j : ℕ) (_hj : j≤active.length-1) :
      (cachedLateCandidate a b (endpoints a b) H (point ((a+b)/2)).entropy.nonneg
        (slopeBox (endpoints a b)) active[j]!).Holds (lateNode active[j]! x) :=
    lateCandidate_sound (holds_endpoints hx) hh (fun _ ht => holds_endpoints ht) hx _
  have H := minPrefix_sound _ (fun j => lateNode active[j]! x) (active.length-1) hf
  have hlen : active.length-1+1=active.length := by have := hv.length_pos; omega
  rw [activeLateBox]
  have he := active_min_eq hv hspan
  rw [←he]
  simpa only [hlen] using H

end
end Frankl.CertificateFeature
