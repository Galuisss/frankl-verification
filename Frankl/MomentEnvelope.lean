import Frankl.Baseline
import Frankl.EntropyEnclosure

namespace Frankl
open Real Certificate Numerics

theorem tau_precise : 49657/100000 < tau ∧ tau < 49658/100000 := by
  have h := contactRoot_mem
  norm_num [contactLo,contactHi] at h
  have hlo : (0.690907738:ℝ) ≤ contactRoot := by linarith [h.1]
  have hhi : contactRoot ≤ (0.690907740:ℝ) := by linarith [h.2]
  have hr : 0 ≤ contactRoot := by linarith
  have hs : 0 ≤ 1-contactRoot := by linarith
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.690907738) hlo 2
  have hu := pow_le_pow_left₀ hr hhi 2
  have hpl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.690907740) (sub_le_sub_left hhi 1) 2
  have hpu := pow_le_pow_left₀ hs (sub_le_sub_left hlo 1) 2
  have hdl := mul_le_mul hl hpl (by norm_num : 0 ≤ (1-0.690907740:ℝ)^2) (sq_nonneg _)
  have hdu := mul_le_mul hu hpu (sq_nonneg _) (by norm_num : 0 ≤ (0.690907740:ℝ)^2)
  have hd : 0 < contactRoot^2*(1-contactRoot)^2 := by nlinarith
  rw [tau, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith

namespace Numerics
def diagonalLower (a b : ℚ) := a^2*(1+(49657/100000)*(1-b)^2)
def diagonalUpper (a b : ℚ) := min 1 (b^2*(1+(49658/100000)*(1-a)^2))

theorem diagonal_enclosed {a b : ℚ} {x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : Encloses a b x) : Encloses (diagonalLower a b) (diagonalUpper a b) (diagonalInput x) := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have h0 := ha'.trans hx.1
  have h1 := hx.2.trans hb'
  have hL := pow_le_pow_left₀ ha' hx.1 2
  have hU := pow_le_pow_left₀ h0 hx.2 2
  have hL' := pow_le_pow_left₀ (sub_nonneg.mpr hb') (sub_le_sub_left hx.2 1) 2
  have hU' := pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left hx.1 1) 2
  have hτl := mul_le_mul tau_precise.1.le hL' (sq_nonneg _) tau_bounds.1.le
  have hτu := mul_le_mul tau_precise.2.le hU' (sq_nonneg _) (by norm_num)
  have hh := (diagonalInput_unit ⟨h0,h1⟩).2
  unfold Encloses diagonalLower diagonalUpper
  push_cast
  constructor
  · rw [diagonalInput_eq]
    exact mul_le_mul hL (by linarith only [hτl]) (by positivity) (sq_nonneg _)
  · apply le_min hh
    rw [diagonalInput_eq]
    exact mul_le_mul hU (by linarith only [hτu]) (by nlinarith [mul_nonneg tau_bounds.1.le (sq_nonneg (1-x))])
      (sq_nonneg _)

def checkMomentCell (a b : ℚ) : Bool :=
  let y := (entropyBounds a b 14).2 - 27/400
  let d := (entropyBounds (diagonalLower a b) (diagonalUpper a b) 14).1
  decide (0 ≤ a ∧ b ≤ 1 ∧ (y ≤ 0 ∨ y^2*(693147180561/10^12) ≤ (4/5)^2*d))

theorem checkMomentCell_sound (a b : ℚ) (h : checkMomentCell a b = true) (x : ℝ)
    (hx : Encloses a b x) : Real.binEntropy x ≤ (4/5)*phi x+27/400 := by
  simp only [checkMomentCell,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hy⟩ := h
  have H := (entropyBounds_sound ha hb hx 14).2
  have hφ : 0 ≤ phi x := sqrt_nonneg _
  rcases hy with hy|hy
  · have hu := Rat.cast_le (K := ℝ) |>.mpr hy
    push_cast at hu
    linarith
  · have hD := diagonal_enclosed ha hb hx
    have hl : 0 ≤ diagonalLower a b := by unfold diagonalLower; positivity
    have hr : diagonalUpper a b ≤ 1 := min_le_left ..
    have HD := (entropyBounds_sound hl hr hD 14).1
    have H' := (Rat.cast_le (K := ℝ)).mpr hy
    push_cast at H'
    have hu := log_two_upper
    push_cast at hu
    have hi := diagonalInput_unit
      ⟨(Rat.cast_nonneg.mpr ha).trans hx.1, hx.2.trans (by exact_mod_cast hb)⟩
    have hphiSq := Real.sq_sqrt (div_nonneg (binEntropy_nonneg hi.1 hi.2) (log_pos (by norm_num : (1:ℝ)<2)).le)
    change (phi x)^2 = _ at hphiSq
    have hlog := log_pos (by norm_num : (1:ℝ)<2)
    have hphiSq' := (eq_div_iff hlog.ne').mp hphiSq
    let y : ℝ := ((entropyBounds a b 14).2:ℝ) - 27/400
    have hle : y^2*log 2 ≤ ((4/5)*phi x)^2*log 2 := by
      dsimp [y]
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (((entropyBounds a b 14).2:ℝ)-27/400))]
    have h₁ := (mul_le_mul_iff_left₀ hlog).mp hle
    have h₂ : y ≤ (4/5)*phi x := le_of_sq_le_sq h₁ (by positivity)
    dsimp [y] at h₂
    linarith

end Numerics
end Frankl

namespace Frankl.Numerics
def MomentRange (j k : ℕ) : Prop :=
  ∀ x : ℝ, (j:ℝ)/2^k ≤ x → x ≤ ((j:ℝ)+1)/2^k → Real.binEntropy x ≤ (4/5)*phi x + 27/400

theorem moment_range_leaf {j k : ℕ}
    (H : checkMomentCell ((j:ℚ)/2^k) (((j:ℚ)+1)/2^k) = true) : MomentRange j k := by
  intro x hl hu
  apply checkMomentCell_sound _ _ H
  simpa only [Certificate.Encloses, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using And.intro hl hu

theorem moment_range_join {j k : ℕ} (hl : MomentRange (2*j) (k+1))
    (hr : MomentRange (2*j+1) (k+1)) : MomentRange j k := by
  intro x ha hb
  rcases le_total x ((2*(j:ℝ)+1)/2^(k+1)) with h|h
  · apply hl
    · push_cast
      simpa only [pow_succ] using (show 2*(j:ℝ)/(2^k*2) ≤ x by
        rwa [show 2*(j:ℝ)/(2^k*2) = (j:ℝ)/2^k by ring])
    · simpa using h
  · apply hr
    · simpa using h
    · push_cast
      rw [pow_succ,show (2*(j:ℝ)+1+1)/(2^k*2) = ((j:ℝ)+1)/2^k by ring]
      exact hb

end Frankl.Numerics
