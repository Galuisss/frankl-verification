import Frankl.TwoBitDerivative

/-! Explicit presence laws on a two-element trace and their independent unions. -/

noncomputable section

namespace Frankl

open Real

abbrev TwoBit := Bool × Bool

def twoBitCell (p t δ : ℝ) : TwoBit → ℝ
  | (false, false) => (1 - p) * (1 - t) + δ
  | (false, true) => (1 - p) * t - δ
  | (true, false) => p * (1 - t) - δ
  | (true, true) => p * t + δ

def twoBitProductCell (p t : ℝ) : TwoBit → ℝ := twoBitCell p t 0

def twoBitSign (z : TwoBit) : ℝ := if z.1 = z.2 then 1 else -1

@[simp] theorem twoBitCell_total (p t δ : ℝ) : ∑ z : TwoBit, twoBitCell p t δ z = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, twoBitCell]
  ring

@[simp] theorem twoBitSign_sq (z : TwoBit) : twoBitSign z ^ 2 = 1 := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> norm_num [twoBitSign]

@[simp] theorem twoBitSign_sum : ∑ z : TwoBit, twoBitSign z = 0 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, twoBitSign]

theorem twoBitCell_affine (p t δ : ℝ) (z : TwoBit) :
    twoBitCell p t δ z = twoBitProductCell p t z + twoBitSign z * δ := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> norm_num [twoBitCell, twoBitProductCell, twoBitSign] <;> ring

def twoBitUnionCell (p t δ : ℝ) : TwoBit → ℝ
  | (false, false) => ((1 - p) * (1 - t) + δ) ^ 2
  | (false, true) => (1 - p) ^ 2 - ((1 - p) * (1 - t) + δ) ^ 2
  | (true, false) => (1 - t) ^ 2 - ((1 - p) * (1 - t) + δ) ^ 2
  | (true, true) => 1 - (1 - p) ^ 2 - (1 - t) ^ 2 + ((1 - p) * (1 - t) + δ) ^ 2

def twoBitLaw (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) : FiniteLaw TwoBit :=
  ⟨twoBitCell p t δ, h, twoBitCell_total p t δ⟩

def twoBitOr (z : TwoBit × TwoBit) : TwoBit := (z.1.1 || z.2.1, z.1.2 || z.2.2)

theorem twoBitUnion_mass (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) (z : TwoBit) :
    (((twoBitLaw p t δ h).prod (twoBitLaw p t δ h)).map twoBitOr).mass z = twoBitUnionCell p t δ z := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;>
    simp [FiniteLaw.map_mass, FiniteLaw.prod, twoBitLaw, twoBitOr, twoBitCell, twoBitUnionCell,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem twoBitUnion_nonneg (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) (z : TwoBit) :
    0 ≤ twoBitUnionCell p t δ z := by
  rw [← twoBitUnion_mass p t δ h z]
  exact (((twoBitLaw p t δ h).prod (twoBitLaw p t δ h)).map twoBitOr).nonneg z

def twoBitK (p t : ℝ) : ℝ := p * (1 - p) * t * (1 - t)

def twoBitKL (p t δ : ℝ) : ℝ :=
  ∑ z : TwoBit, twoBitCell p t δ z * (log (twoBitCell p t δ z) - log (twoBitProductCell p t z))

def twoBitGain (p t δ : ℝ) : ℝ :=
  ∑ z : TwoBit, (twoBitCell p t δ z - twoBitUnionCell p t δ z) * log (twoBitCell p t δ z)

def twoBitLogRatio (p t δ : ℝ) (z : TwoBit) : ℝ :=
  log (twoBitCell p t δ z) - log (twoBitProductCell p t z)

theorem twoBitProduct_pos {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1) :
    ∀ z, 0 < twoBitProductCell p t z := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> dsimp [twoBitProductCell, twoBitCell] <;> simp only [add_zero, sub_zero] <;> positivity

theorem twoBitK_pos {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1) :
    0 < twoBitK p t := by unfold twoBitK; positivity

theorem twoBitLaw_fst (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoBitLaw p t δ h).map Prod.fst = FiniteLaw.bernoulli p hp hp1 := by
  ext b
  cases b <;> simp [FiniteLaw.map_mass, twoBitLaw, twoBitCell, FiniteLaw.bernoulli,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem twoBitLaw_snd (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (twoBitLaw p t δ h).map Prod.snd = FiniteLaw.bernoulli t ht ht1 := by
  ext b
  cases b <;> simp [FiniteLaw.map_mass, twoBitLaw, twoBitCell, FiniteLaw.bernoulli,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem twoBitLaw_entropy_ge_binEntropy (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy p ≤ (twoBitLaw p t δ h).entropy := by
  have he := (twoBitLaw p t δ h).entropy_map_le Prod.fst
  rwa [twoBitLaw_fst p t δ h hp hp1, FiniteLaw.entropy_bernoulli] at he

end Frankl
