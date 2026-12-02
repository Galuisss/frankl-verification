import Frankl.MixedBoxes
import Frankl.ResidualCheck

namespace Frankl.Numerics
open Real Set Certificate Box
noncomputable section

def Piece.slope : Piece → ℝ → ℝ
  | .baseline,x => sqrt tau*(1-2*x)
  | .linear,_ => 1
  | .circle,x => -x/circleResponse x

def Piece.Domain : Piece → ℝ → Prop
  | .baseline,x => x ∈ Ioo (0:ℝ) 1
  | .linear,x => 0<x ∧ x ≤ 1/2
  | .circle,x => 1/2 ≤ x ∧ x ≤ 139/200

theorem Piece.domain_interior {p : Piece} {x : ℝ} (h : p.Domain x) : x ∈ Ioo (0:ℝ) 1 := by
  cases p with
  | baseline => exact h
  | linear => exact ⟨h.1,by linarith [h.2]⟩
  | circle => exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem Piece.domain_response {p : Piece} {x : ℝ} (h : p.Domain x) : IsResponse x (p.response x) := by
  cases p with
  | baseline => exact baseResponse_admissible (Ioo_subset_Icc_self h)
  | linear => exact ⟨h.1.le,le_rfl,show x ≤ 1-x by linarith [h.2]⟩
  | circle => exact circle_admissible h.1 (by linarith [h.2])

theorem Piece.hasDeriv {p : Piece} {x : ℝ} (h : p.Domain x) : HasDerivAt p.response (p.slope x) x := by
  cases p with
  | baseline =>
    have H := ((hasDerivAt_id x).const_mul (sqrt tau)).mul ((hasDerivAt_id x).const_sub 1)
    convert H using 1
    · rfl
    · simp only [id_eq, Piece.slope]; ring
  | linear => exact hasDerivAt_id x
  | circle =>
    have hs := pow_le_pow_left₀ (show 0≤x by linarith [h.1]) h.2 2
    have hn : (1/2-x^2) ≠ 0 := by linarith
    have H := ((((hasDerivAt_id x).pow 2).const_sub (1/2)).sqrt hn)
    convert H using 1
    · rfl
    · simp only [id_eq,Pi.pow_apply,Piece.slope,circleResponse]
      ring

def mixedK (p q : Piece) (x y : ℝ) := gainWeight*binEntropy (x*y+p.response x*q.response y)-deficit x y
def mixedKx (p q : Piece) (x y : ℝ) :=
  gainWeight*logSlope (x*y+p.response x*q.response y)*(y+p.slope x*q.response y)
    -binEntropy y-y*log (y*(1-x)/(1-x*y))

theorem mixedK_comm (p q : Piece) (x y : ℝ) : mixedK p q x y = mixedK q p y x := by
  unfold mixedK; rw [deficit_symm x y,mul_comm x y,mul_comm (p.response x) (q.response y)]

theorem mixedK_hasDeriv {p q : Piece} {x y : ℝ} (hx : p.Domain x) (hy : q.Domain y) :
    HasDerivAt (fun z => mixedK p q z y) (mixedKx p q x y) x := by
  have xu := Piece.domain_interior hx
  have yu := Piece.domain_interior hy
  have i0 := Piece.domain_response hx
  have j0 := Piece.domain_response hy
  have hxy : x*y ∈ Ioo (0:ℝ) 1 := ⟨mul_pos xu.1 yu.1,(mul_lt_of_lt_one_left yu.1 xu.2).trans yu.2⟩
  have hI : x*y+p.response x*q.response y ∈ Ioo (0:ℝ) 1 := by
    have hp := mul_le_mul i0.2.1 j0.2.2 j0.1 xu.1.le
    exact ⟨add_pos_of_pos_of_nonneg hxy.1 (mul_nonneg i0.1 j0.1),by nlinarith [xu.2]⟩
  have hF := ((hasDerivAt_id x).mul_const y).add ((Piece.hasDeriv hx).mul_const (q.response y))
  have hH := ((hasDerivAt_binEntropy hI.1.ne' hI.2.ne).comp x hF).const_mul gainWeight
  have hD := (((hasDerivAt_id x).mul_const (binEntropy y)).add
    ((hasDerivAt_binEntropy xu.1.ne' xu.2.ne).const_mul y)).sub
    ((hasDerivAt_binEntropy hxy.1.ne' hxy.2.ne).comp x ((hasDerivAt_id x).mul_const y))
  have H := hH.sub hD
  convert H using 1
  · rfl
  · unfold mixedKx logSlope
    simp only [id_eq,Pi.add_apply,one_mul]
    rw [log_div (mul_pos yu.1 (sub_pos.mpr xu.2)).ne' (sub_pos.mpr hxy.2).ne',
      log_mul yu.1.ne' (sub_pos.mpr xu.2).ne',log_mul xu.1.ne' yu.1.ne']
    ring

end

def domainCheck (p : Piece) (a b : ℚ) : Bool := decide (0<a ∧ b<1) &&
  match p with | .baseline => true | .linear => decide (b ≤ 1/2)
               | .circle => decide (1/2 ≤ a ∧ b ≤ 139/200)

theorem domainCheck_sound {p : Piece} {a b : ℚ} {x : ℝ} (h : domainCheck p a b = true)
    (hx : Encloses a b x) : p.Domain x := by
  cases p <;> simp only [domainCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.and_true] at h
  · exact ⟨(Rat.cast_pos.mpr h.1).trans_le hx.1,hx.2.trans_lt (by exact_mod_cast h.2)⟩
  · exact ⟨(Rat.cast_pos.mpr h.1.1).trans_le hx.1,hx.2.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2)⟩
  · exact ⟨(show (1/2:ℝ)≤a by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.1).trans hx.1,hx.2.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2)⟩

local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def responseSlopeBox (p : Piece) (X : Box) : Box :=
  match p with
  | .baseline => Box.root exactTau ⊠ (point 1 ⊟ point 2 ⊠ X)
  | .linear => point 1
  | .circle => (point 0 ⊟ X) ⊠ Box.inverse (responseBox .circle X)

theorem responseSlopeBox_sound (p : Piece) {X : Box} {x : ℝ} (hx : X.Holds x) :
    (responseSlopeBox p X).Holds (p.slope x) := by
  cases p with
  | baseline => simpa only [responseSlopeBox,Piece.slope,Rat.cast_one,Rat.cast_ofNat] using
      exactTau_sound.root.times ((holds_point 1).minus ((holds_point 2).times hx))
  | linear => exact_mod_cast holds_point 1
  | circle =>
    simpa only [responseSlopeBox,Piece.slope,Piece.response,Rat.cast_zero,zero_sub,div_eq_mul_inv]
      using ((holds_point 0).minus hx).times (responseBox_sound Piece.circle hx).inverse

def kBox (p q : Piece) (X Y : Box) : Box :=
  let xy := X ⊠ Y
  let I := xy ⊞ responseBox p X ⊠ responseBox q Y
  qBox ⊠ I.entropy ⊟ (X ⊠ Y.entropy ⊞ Y ⊠ X.entropy ⊟ xy.entropy)

def dxBox (p q : Piece) (X Y : Box) : Box :=
  let xy := X ⊠ Y
  let I := xy ⊞ responseBox p X ⊠ responseBox q Y
  qBox ⊠ slopeBox I ⊠ (Y ⊞ responseSlopeBox p X ⊠ responseBox q Y) ⊟ Y.entropy
    ⊟ Y ⊠ (Y ⊠ (point 1 ⊟ X) ⊠ Box.inverse (point 1 ⊟ xy)).logarithm

theorem kBox_sound {p q : Piece} {X Y : Box} {x y : ℝ}
    (hx : X.Holds x) (hy : Y.Holds y) (hp : p.Domain x) (hq : q.Domain y) :
    (kBox p q X Y).Holds (mixedK p q x y) := by
  have hu := Ioo_subset_Icc_self (Piece.domain_interior hp)
  have hv := Ioo_subset_Icc_self (Piece.domain_interior hq)
  have hxy := hx.times hy
  have hI := (hxy.plus ((responseBox_sound p hx).times (responseBox_sound q hy))).entropy
    ((Piece.domain_response hp).joint (Piece.domain_response hq))
  exact (qBox_sound.times hI).minus (((hx.times (hy.entropy hv)).plus (hy.times (hx.entropy hu))).minus
    (hxy.entropy ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩))

theorem dxBox_sound {p q : Piece} {X Y : Box} {x y : ℝ}
    (hx : X.Holds x) (hy : Y.Holds y) (hq : q.Domain y) :
    (dxBox p q X Y).Holds (mixedKx p q x y) := by
  have hxy := hx.times hy
  have hI := hxy.plus ((responseBox_sound p hx).times (responseBox_sound q hy))
  have H := (((qBox_sound.times (slopeBox_sound hI)).times (hy.plus
    ((responseSlopeBox_sound p hx).times (responseBox_sound q hy)))).minus
    (hy.entropy (Ioo_subset_Icc_self (Piece.domain_interior hq)))).minus (hy.times
    (((hy.times ((holds_point 1).minus hx)).times ((holds_point 1).minus hxy).inverse).logarithm))
  simpa only [mixedKx,dxBox,Rat.cast_one,div_eq_mul_inv] using H

end Frankl.Numerics
