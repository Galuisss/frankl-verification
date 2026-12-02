import Frankl.BaseKernel
import Frankl.BaselineDiagonal
import Frankl.ResidualCheck

namespace Frankl
open Real Set Finset
noncomputable section

/-- Secant quotient for the k-th power, defined also at coincident points. -/
def powerSecant (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => x*powerSecant x y k+y^k

theorem sub_pow_factor (x y : ℝ) (k : ℕ) : x^k-y^k = (x-y)*powerSecant x y k := by
  induction k with
  | zero => simp [powerSecant]
  | succ k ih => simp only [pow_succ,powerSecant]; linear_combination x*ih

theorem hasSum_distance {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => (x-y)^2 * (kernelWeight n*(1-powerSecant x y (n+2))^2))
      (deficit x x + deficit y y - 2*deficit x y) := by
  apply (((hasSum_deficit hx hx).add (hasSum_deficit hy hy)).sub ((hasSum_deficit hx hy).mul_left 2)).congr_fun
  intro n
  have H : kernelFeature n x-kernelFeature n y=(x-y)*(1-powerSecant x y (n+2)) := by
    unfold kernelFeature; linarith only [sub_pow_factor x y (n+2)]
  calc _ = kernelWeight n*((x-y)*(1-powerSecant x y (n+2)))^2 := by ring
       _ = _ := by rw [←H];ring

theorem powerSecant_upper {x y a : ℝ} (hx : x ∈ Icc (0:ℝ) a) (hy : y ∈ Icc (0:ℝ) a) (k : ℕ) :
    powerSecant x y (k+1) ≤ ((k:ℝ)+1)*a^k := by
  have ha : 0 ≤ a := hx.1.trans hx.2
  induction k with
  | zero => simp [powerSecant]
  | succ k ih =>
    simp only [powerSecant] at ⊢
    have hs : 0 ≤ powerSecant x y (k+1) := by
      have h (l) : 0 ≤ powerSecant x y l := by
        induction l with
        | zero => simp [powerSecant]
        | succ l ih => exact add_nonneg (mul_nonneg hx.1 ih) (pow_nonneg hy.1 _)
      exact h _
    have hm := mul_le_mul hx.2 ih hs ha
    have hp := pow_le_pow_left₀ hy.1 hy.2 (k+1)
    change x*powerSecant x y (k+1)+y^(k+1) ≤ _
    push_cast
    nlinarith only [hm,hp,pow_succ a k]

private theorem tailSecant_upper {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (139/200))
    (hy : y ∈ Icc (0:ℝ) (139/200)) (k : ℕ) :
    powerSecant x y (k+20) ≤ 20*(139/200)^19 := by
  have hmono (i : ℕ) : (((i:ℝ)+20)+1)*(139/200)^(i+20) ≤ ((i:ℝ)+20)*(139/200)^(i+19) := by
    rw [show i+20=i+19+1 by omega,pow_succ]
    have ht : ((i:ℝ)+20+1)*(139/200) ≤ i+20 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    nlinarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg (by norm_num : (0:ℝ)≤139/200) (i+19))]
  have H (i : ℕ) : ((i:ℝ)+20)*(139/200)^(i+19) ≤ 20*(139/200)^19 := by
    induction i with
    | zero => simp
    | succ i ih =>
      convert (hmono i).trans ih using 1 <;> push_cast <;> ring
  have h := powerSecant_upper hx hy (k+19)
  convert h.trans (le_of_eq (by push_cast; ring) |>.trans (H k)) using 1

def arcEnergyFloor (x y : ℝ) :=
  (∑ n ∈ range 18, kernelWeight n*(1-powerSecant x y (n+2))^2) +
    (1-20*(139/200)^19)^2/19

theorem arc_energy_lower {x y : ℝ} (hx : x ∈ arcBand) (hy : y ∈ arcBand) :
    (x-y)^2*arcEnergyFloor x y ≤ deficit x x+deficit y y-2*deficit x y := by
  have X : x ∈ Icc (0:ℝ) (139/200) := ⟨by linarith [hx.1],hx.2⟩
  have Y : y ∈ Icc (0:ℝ) (139/200) := ⟨by linarith [hy.1],hy.2⟩
  have H := hasSum_distance (y := y) (x := x) ⟨X.1,by linarith [X.2]⟩ ⟨Y.1,by linarith [Y.2]⟩
  have tail := (hasSum_nat_add_iff' 18).mpr H
  have w := (hasSum_nat_add_iff' 18).mpr hasSum_kernelWeight
  have wval : 1 - ∑ i ∈ range 18, kernelWeight i = 1/19 := by norm_num [kernelWeight,sum_range_succ]
  rw [wval] at w
  let C := (1-20*(139/200:ℝ)^19)^2
  have hlo : 0 ≤ 1-20*(139/200:ℝ)^19 := by norm_num
  have hL := hasSum_le (g := fun n => (x-y)^2*(kernelWeight (n+18)*
      (1-powerSecant x y (n+18+2))^2)) (fun n => by
    have hs := tailSecant_upper X Y n
    have hsq : C ≤ (1-powerSecant x y (n+18+2))^2 := by
      exact pow_le_pow_left₀ hlo (by change 1-_≤1-_; linarith) 2
    calc (x-y)^2*C*kernelWeight (n+18) = (x-y)^2*(kernelWeight (n+18)*C) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (kernelWeight_pos _).le) (sq_nonneg _))
    (w.mul_left ((x-y)^2*C)) tail
  simp only [← mul_sum] at hL
  dsimp [arcEnergyFloor,C] at *
  linarith only [hL]

end
end Frankl
