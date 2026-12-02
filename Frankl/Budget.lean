import Frankl.EntropyFinite
import Frankl.EntropyCoupling
import Frankl.EntropyProcess
import Frankl.Family

/-! Entropy budgets for finite union-closed families. -/

noncomputable section

namespace Frankl

open scoped BigOperators
open Finset

namespace FiniteLaw

variable {Ω β : Type*} [Fintype Ω] [Fintype β]

/-- A finite output with `N` possible values caps every refined local entropy budget. -/
theorem sum_local_entropy_le_log_card (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (n : ℕ)
    {H : ℕ → Type*} [∀ i, Fintype (H i)] (history : (i : ℕ) → Ω → H i)
    (decode : (i : ℕ) → H i → Fin i → Bool)
    (hdecode : ∀ i ω, decode i (history i ω) = bitPrefix X i ω)
    (output : Ω → β) (encode : β → Fin n → Bool)
    (houtput : encode ∘ output = bitPrefix X n) :
    (∑ i ∈ range n, p.conditionalEntropyOf (fun ω => X ω i) (history i)) ≤
      Real.log (Fintype.card β) := by
  have h := p.sum_conditionalEntropyOf_le X n history decode hdecode
  have he := (p.map output).entropy_map_le encode
  rw [map_map, houtput] at he
  exact h.trans (he.trans (p.map output).entropy_le_log_card)

end FiniteLaw

variable {α Ω : Type*} [DecidableEq α] [Fintype Ω]

/-- Every coupling of two members has a union output in the original family. -/
def unionOutput {F : Family α} (hF : UnionClosed F)
    (A B : Ω → {C // C ∈ F}) (ω : Ω) : {C // C ∈ F} :=
  ⟨(A ω).1 ∪ (B ω).1, hF (A ω).2 (B ω).2⟩

/-- The global entropy budget for an arbitrary coupled-union process. Histories
may retain both input prefixes and any previously shared randomness. -/
theorem coupled_union_entropy_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw Ω) (A B : Ω → {C // C ∈ F}) (coord : ℕ → α) (n : ℕ)
    {H : ℕ → Type*} [∀ i, Fintype (H i)] (history : (i : ℕ) → Ω → H i)
    (decode : (i : ℕ) → H i → Fin i → Bool)
    (hdecode : ∀ i ω, decode i (history i ω) =
      bitPrefix (fun ω j => decide (coord j ∉ (A ω).1 ∪ (B ω).1)) i ω) :
    (∑ i ∈ range n, p.conditionalEntropyOf
      (fun ω => decide (coord i ∉ (A ω).1 ∪ (B ω).1)) (history i)) ≤
      Real.log F.card := by
  let output := unionOutput hF A B
  let encode : {C // C ∈ F} → Fin n → Bool :=
    fun C j => decide (coord j ∉ C.1)
  have h := p.sum_local_entropy_le_log_card
    (fun ω i => decide (coord i ∉ (A ω).1 ∪ (B ω).1)) n history decode hdecode
    output encode rfl
  simpa using h

/-- Independent samples give the explicit product-posterior budget from §2. -/
theorem independent_union_entropy_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw {C // C ∈ F}) (coord : ℕ → α) (n : ℕ) :
    (∑ i ∈ range n, ∑ c : Fin i → Bool, ∑ d : Fin i → Bool,
      (p.map (bitPrefix (fun C j => decide (coord j ∉ C.1)) i)).mass c *
      (p.map (bitPrefix (fun C j => decide (coord j ∉ C.1)) i)).mass d *
      Real.binEntropy
        ((((p.conditionOr (bitPrefix (fun C j => decide (coord j ∉ C.1)) i) c).map
          (fun C => decide (coord i ∉ C.1))).mass true) *
        (((p.conditionOr (bitPrefix (fun C j => decide (coord j ∉ C.1)) i) d).map
          (fun C => decide (coord i ∉ C.1))).mass true))) ≤ Real.log F.card := by
  let X : {C // C ∈ F} → ℕ → Bool := fun C j => decide (coord j ∉ C.1)
  let history : (i : ℕ) → ({C // C ∈ F} × {C // C ∈ F}) →
      ((Fin i → Bool) × (Fin i → Bool)) :=
    fun i z => (bitPrefix X i z.1, bitPrefix X i z.2)
  let decode : (i : ℕ) → ((Fin i → Bool) × (Fin i → Bool)) → Fin i → Bool :=
    fun _ z j => z.1 j && z.2 j
  have hd : ∀ i z, decode i (history i z) =
      bitPrefix (fun z j => decide (coord j ∉ z.1.1 ∪ z.2.1)) i z := by
    intro i z
    funext j
    simp [decode, history, X, bitPrefix, Finset.mem_union, not_or]
  have h := coupled_union_entropy_budget hF (p.prod p) Prod.fst Prod.snd coord n
    history decode hd
  have he (i : ℕ) :
      (fun z : {C // C ∈ F} × {C // C ∈ F} => decide (coord i ∉ z.1.1 ∪ z.2.1)) =
        fun z => X z.1 i && X z.2 i := by
    funext z
    simp [X, Finset.mem_union, not_or]
  simp_rw [he] at h
  simp only [history] at h
  have hh (i : ℕ) := FiniteLaw.independent_and_conditionalEntropy p p
    (fun C => X C i) (fun C => X C i) (bitPrefix X i) (bitPrefix X i)
  simp_rw [hh] at h
  exact h

/-- The full sequential shared-sign protocol has the entropy cap required in §2.
The reference row law is arbitrary; for the paper it is uniform on `F`. -/
theorem shared_sign_union_entropy_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw {C // C ∈ F}) (coord : ℕ → α)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (n : ℕ) :
    (∑ i ∈ range n, p.sharedLocalEntropy
      (fun C j => decide (coord j ∉ C.1)) f hf i) ≤ Real.log F.card := by
  let X : {C // C ∈ F} → ℕ → Bool := fun C j => decide (coord j ∉ C.1)
  let q := p.taggedPrefixLaw X f hf n
  haveI : Nonempty {C // C ∈ F} := p.nonempty
  have hrange : ∀ z : TaggedBitWord n, q.mass z ≠ 0 →
      ∃ C : {C // C ∈ F}, bitPrefix X n C = unionWord z := by
    intro z hz
    have hleft : (p.map (bitPrefix X n)).mass z.2.1 ≠ 0 := by
      intro hzero
      have hm : (q.map (fun z => z.2.1)).mass z.2.1 = 0 := by
        rw [FiniteLaw.taggedPrefixLaw_first]
        exact hzero
      exact hz (q.mass_eq_zero_of_map_mass_zero (fun z => z.2.1) z.2.1 hm z rfl)
    have hright : (p.map (bitPrefix X n)).mass z.2.2 ≠ 0 := by
      intro hzero
      have hm : (q.map (fun z => z.2.2)).mass z.2.2 = 0 := by
        rw [FiniteLaw.taggedPrefixLaw_second]
        exact hzero
      exact hz (q.mass_eq_zero_of_map_mass_zero (fun z => z.2.2) z.2.2 hm z rfl)
    obtain ⟨A,hA⟩ := p.exists_preimage_of_map_mass_ne_zero (bitPrefix X n) z.2.1 hleft
    obtain ⟨B,hB⟩ := p.exists_preimage_of_map_mass_ne_zero (bitPrefix X n) z.2.2 hright
    refine ⟨⟨A.1 ∪ B.1, hF A.2 B.2⟩, ?_⟩
    funext j
    have ha := congrFun hA j
    have hb := congrFun hB j
    change decide (coord j ∉ A.1) = z.2.1 j at ha
    change decide (coord j ∉ B.1) = z.2.2 j at hb
    change decide (coord j ∉ A.1 ∪ B.1) = (z.2.1 j && z.2.2 j)
    rw [← ha, ← hb]
    simp [Finset.mem_union, not_or]
  have hcap := q.entropy_map_le_log_card_of_range unionWord (bitPrefix X n) hrange
  have hlocal := p.sum_sharedLocalEntropy_le X f hf n
  exact hlocal.trans (by simpa [FiniteLaw.unionPrefixLaw, q] using hcap)

def traceFibre (F : Family α) (S z : Finset α) : Family α :=
  F.filter fun A => A ∩ S = z

theorem absence_prefix_injective (F : Family α) (coord : ℕ → α) (n : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i) :
    Function.Injective (bitPrefix (fun (C : {C // C ∈ F}) j => decide (coord j ∉ C.1)) n) := by
  intro A B hAB
  apply Subtype.ext
  ext i
  constructor
  · intro hA
    have hi : i ∈ support F := mem_support.mpr ⟨A.1,A.2,hA⟩
    obtain ⟨j,hj⟩ := hcoverage i hi
    have he := congrFun hAB j
    by_contra hB
    simpa [bitPrefix,hj,hA,hB] using he
  · intro hB
    have hi : i ∈ support F := mem_support.mpr ⟨B.1,B.2,hB⟩
    obtain ⟨j,hj⟩ := hcoverage i hi
    have he := congrFun hAB j
    by_contra hA
    simpa [bitPrefix,hj,hA,hB] using he

/-- Uniform row entropy is exactly the sum of the original posterior entropies. -/
theorem uniform_family_entropy_chain (F : Family α) (hne : F.Nonempty)
    (coord : ℕ → α) (n : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i) :
    letI : Nonempty {C // C ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    (∑ i ∈ range n, (FiniteLaw.uniform {C // C ∈ F}).conditionalEntropyOf
      (fun C => decide (coord i ∉ C.1))
      (bitPrefix (fun C j => decide (coord j ∉ C.1)) i)) = Real.log F.card := by
  letI : Nonempty {C // C ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {C // C ∈ F}
  rw [← p.entropy_bit_chain]
  rw [p.entropy_map_eq_of_injective _ (absence_prefix_injective F coord n hcoverage)]
  simpa only [p,Fintype.card_coe] using FiniteLaw.entropy_uniform (α := {C // C ∈ F})

theorem UnionClosed.traceFibre {F : Family α} (hF : UnionClosed F) (S z : Finset α) :
    UnionClosed (Frankl.traceFibre F S z) := by
  intro A hA B hB
  obtain ⟨hAF, hAz⟩ := mem_filter.mp hA
  obtain ⟨hBF, hBz⟩ := mem_filter.mp hB
  apply mem_filter.mpr
  exact ⟨hF hAF hBF, by simp [union_inter_distrib_right, hAz, hBz]⟩

/-- Nonnegative combinations of the independent and coupled entropy caps,
in the form used for the global budget. -/
theorem global_budget_algebra {ι : Type*} [Fintype ι]
    (U V e s : ι → ℝ) (m lam μ : ℝ)
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hm : 0 ≤ 2 * m - 1)
    (hU : (∑ i : ι, U i) ≤ ∑ i : ι, e i) (hV : (∑ i : ι, V i) ≤ ∑ i : ι, e i) :
    (∑ i : ι, (lam * (U i - e i) + μ * (U i + (2 * m - 1) * V i - 2 * s i * e i) -
      2 * μ * (m - s i) * e i)) ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left hU (add_nonneg hlam hμ)
  have h2 := mul_le_mul_of_nonneg_left hV (mul_nonneg hμ hm)
  have he : (∑ i : ι, (lam * (U i - e i) + μ * (U i + (2 * m - 1) * V i - 2 * s i * e i) -
      2 * μ * (m - s i) * e i)) =
      (lam + μ) * (∑ i : ι, U i) + μ * (2 * m - 1) * (∑ i : ι, V i) -
        (lam + 2 * μ * m) * (∑ i : ι, e i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  nlinarith

/-- The fibre budget retains the coordinate-dependent absence mean. -/
theorem fibre_budget_algebra {ι : Type*} [Fintype ι]
    (U V e a : ι → ℝ) (m : ℝ) (hm : 0 ≤ 2 * m - 1)
    (hU : (∑ i : ι, U i) ≤ ∑ i : ι, e i) (hV : (∑ i : ι, V i) ≤ ∑ i : ι, e i) :
    (∑ i : ι, ((a i - m) * e i +
      (U i + (2 * m - 1) * V i - 2 * a i * e i) / 2)) ≤ 0 := by
  have hV' := mul_le_mul_of_nonneg_left hV hm
  have he : (∑ i : ι, ((a i - m) * e i +
      (U i + (2 * m - 1) * V i - 2 * a i * e i) / 2)) =
      ((∑ i : ι, U i) + (2 * m - 1) * (∑ i : ι, V i) - 2 * m * (∑ i : ι, e i)) / 2 := by
    calc
      _ = ∑ i : ι, (U i + (2 * m - 1) * V i - 2 * m * e i) / 2 := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [← sum_div]
        congr 1
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [he]
  linarith

end Frankl
