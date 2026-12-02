import Frankl.Budget
import Frankl.EntropyUniform
import Frankl.EntropyTransport
import Frankl.Moments

/-! The two entropy budgets instantiated inside actual uniform trace fibres. -/

noncomputable section
namespace Frankl

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open Finset

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

def localEntropy (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) : ℝ :=
  p.conditionalEntropyOf (fun a => X a i) (bitPrefix X i)

def independentLocalEntropy (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) : ℝ :=
  ∑ a : BitWord i, ∑ b : BitWord i,
    (p.map (bitPrefix X i)).mass a * (p.map (bitPrefix X i)).mass b *
      Real.binEntropy (p.bitPosterior X i a * p.bitPosterior X i b)

def bitMean (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) : ℝ :=
  (p.map (fun a => X a i)).mass true

def fibreProtocolBudget (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (m : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, ((p.bitMean X i-m)*p.localEntropy X i +
    (p.independentLocalEntropy X i + (2*m-1)*p.sharedLocalEntropy X f hf i -
      2*p.bitMean X i*p.localEntropy X i)/2)

theorem localEntropy_map {Β : Type*} [Fintype Β] (p : FiniteLaw Ω) (e : Ω → Β)
    (X : Β → ℕ → Bool) (i : ℕ) :
    (p.map e).localEntropy X i = p.localEntropy (fun a => X (e a)) i := by
  unfold localEntropy
  rw [conditionalEntropyOf_map]
  rfl

theorem bitMean_map {Β : Type*} [Fintype Β] (p : FiniteLaw Ω) (e : Ω → Β)
    (X : Β → ℕ → Bool) (i : ℕ) :
    (p.map e).bitMean X i = p.bitMean (fun a => X (e a)) i := by
  unfold bitMean
  rw [map_map]
  rfl

theorem independentLocalEntropy_map {Β : Type*} [Fintype Β] (p : FiniteLaw Ω) (e : Ω → Β)
    (X : Β → ℕ → Bool) (i : ℕ) :
    (p.map e).independentLocalEntropy X i = p.independentLocalEntropy (fun a => X (e a)) i := by
  unfold independentLocalEntropy
  simp only [bitPosterior_map,map_map]
  rfl

end FiniteLaw

variable {α : Type*} [DecidableEq α]

def rowBits (coord : ℕ → α) (A : Finset α) : ℕ → Bool :=
  fun i => decide (coord i ∉ A)

def prefixFibre (F : Family α) (coord : ℕ → α) (k : ℕ) (v : BitWord k) : Family α :=
  F.filter fun A => bitPrefix (rowBits coord) k A = v

theorem UnionClosed.prefixFibre {F : Family α} (hF : UnionClosed F)
    (coord : ℕ → α) (k : ℕ) (v : BitWord k) : UnionClosed (prefixFibre F coord k v) := by
  intro A hA B hB
  obtain ⟨hAF,hAv⟩ := mem_filter.mp hA
  obtain ⟨hBF,hBv⟩ := mem_filter.mp hB
  refine mem_filter.mpr ⟨hF hAF hBF, ?_⟩
  funext j
  have ha := congrFun hAv j
  have hb := congrFun hBv j
  change decide (coord j ∉ A) = v j at ha
  change decide (coord j ∉ B) = v j at hb
  change decide (coord j ∉ A ∪ B) = v j
  have he : decide (coord j ∉ A ∪ B) =
      (decide (coord j ∉ A) && decide (coord j ∉ B)) := by simp [Finset.mem_union,not_or]
  rw [he,ha,hb]
  simp

theorem support_prefixFibre_subset (F : Family α) (coord : ℕ → α) (k : ℕ) (v : BitWord k) :
    support (prefixFibre F coord k v) ⊆ support F := by
  intro i hi
  obtain ⟨A,hA,hi⟩ := mem_support.mp hi
  exact mem_support.mpr ⟨A,(mem_filter.mp hA).1,hi⟩

def prefixEventEquiv (F : Family α) (coord : ℕ → α) (k : ℕ) (v : BitWord k) :
    {A : {A // A ∈ F} // bitPrefix (rowBits coord) k A.1 = v} ≃
      {A // A ∈ prefixFibre F coord k v} where
  toFun A := ⟨A.1.1,mem_filter.mpr ⟨A.1.2,A.2⟩⟩
  invFun A := ⟨⟨A.1,(mem_filter.mp A.2).1⟩,(mem_filter.mp A.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fibreInclusion (F : Family α) (coord : ℕ → α) (k : ℕ) (v : BitWord k) :
    {A // A ∈ prefixFibre F coord k v} → {A // A ∈ F} :=
  fun A => ⟨A.1,(mem_filter.mp A.2).1⟩

theorem uniform_fibre_condition (F : Family α) (hne : F.Nonempty)
    (coord : ℕ → α) (k : ℕ) (v : BitWord k)
    (hv : (prefixFibre F coord k v).Nonempty) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    letI : Nonempty {A // A ∈ prefixFibre F coord k v} := ⟨⟨hv.choose,hv.choose_spec⟩⟩
    (FiniteLaw.uniform {A // A ∈ F}).conditionOr
      (fun A => bitPrefix (rowBits coord) k A.1) v =
    (FiniteLaw.uniform {A // A ∈ prefixFibre F coord k v}).map
      (fibreInclusion F coord k v) := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  letI : Nonempty {A // A ∈ prefixFibre F coord k v} := ⟨⟨hv.choose,hv.choose_spec⟩⟩
  let Y : {A // A ∈ F} → BitWord k := fun A => bitPrefix (rowBits coord) k A.1
  have hQ : Nonempty {A // Y A = v} := by
    obtain ⟨A,hA⟩ := hv
    exact ⟨⟨⟨A,(mem_filter.mp hA).1⟩,(mem_filter.mp hA).2⟩⟩
  letI := hQ
  rw [FiniteLaw.uniform_condition Y v hQ]
  have hu := FiniteLaw.map_uniform_equiv (prefixEventEquiv F coord k v)
  rw [← hu,FiniteLaw.map_map]
  congr 2 <;> exact Subsingleton.elim _ _

/-- The fibre protocol is freshly run on its own uniform rows. Every quantity
in this inequality is defined from that actual finite family. -/
theorem actual_fibre_budget {F : Family α} (hF : UnionClosed F)
    (coord : ℕ → α) (n k : ℕ) (v : BitWord k)
    (hne : (prefixFibre F coord k v).Nonempty)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) :
    let G := prefixFibre F coord k v
    letI : Nonempty {A // A ∈ G} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ G}
    let X := fun (A : {A // A ∈ G}) => rowBits coord A.1
    (∑ i : Fin n, ((p.bitMean X i-m)*p.localEntropy X i +
      (p.independentLocalEntropy X i + (2*m-1)*p.sharedLocalEntropy X f hf i -
        2*p.bitMean X i*p.localEntropy X i)/2)) ≤ 0 := by
  let G := prefixFibre F coord k v
  letI : Nonempty {A // A ∈ G} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ G}
  let X := fun (A : {A // A ∈ G}) => rowBits coord A.1
  have hG := hF.prefixFibre coord k v
  have hcovG : ∀ i ∈ support G, ∃ j : Fin n, coord j = i :=
    fun i hi => hcoverage i (support_prefixFibre_subset F coord k v hi)
  have he : (∑ i ∈ range n, p.localEntropy X i) = Real.log G.card := by
    exact uniform_family_entropy_chain G hne coord n hcovG
  have hU : (∑ i ∈ range n, p.independentLocalEntropy X i) ≤ Real.log G.card := by
    exact independent_union_entropy_budget hG p coord n
  have hV := shared_sign_union_entropy_budget hG p coord f hf n
  have hfin (g : ℕ → ℝ) : (∑ i : Fin n, g i) = ∑ i ∈ range n, g i := by
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  apply fibre_budget_algebra
    (U := fun i : Fin n => p.independentLocalEntropy X i)
    (V := fun i : Fin n => p.sharedLocalEntropy X f hf i)
    (e := fun i : Fin n => p.localEntropy X i)
    (a := fun i : Fin n => p.bitMean X i) m hm
  · rw [hfin,hfin,he]
    exact hU
  · rw [hfin,hfin,he]
    exact hV

/-- The same actual fibre budget, expressed on the original rows conditioned on
their early trace. This is the form consumed by posterior martingale estimates. -/
theorem conditioned_fibre_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n k : ℕ) (v : BitWord k)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let Y := fun (A : {A // A ∈ F}) => bitPrefix (rowBits coord) k A.1
    let r := p.conditionOr Y v
    let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
    (p.map Y).mass v ≠ 0 →
    (∑ i : Fin n, ((r.bitMean X i-m)*r.localEntropy X i +
      (r.independentLocalEntropy X i + (2*m-1)*r.sharedLocalEntropy X f hf i -
        2*r.bitMean X i*r.localEntropy X i)/2)) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let Y := fun (A : {A // A ∈ F}) => bitPrefix (rowBits coord) k A.1
  let r := p.conditionOr Y v
  let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
  change (p.map Y).mass v ≠ 0 →
    (∑ i : Fin n, ((r.bitMean X i-m)*r.localEntropy X i +
      (r.independentLocalEntropy X i + (2*m-1)*r.sharedLocalEntropy X f hf i -
        2*r.bitMean X i*r.localEntropy X i)/2)) ≤ 0
  intro hv
  obtain ⟨A,hA⟩ := p.exists_preimage_of_map_mass_ne_zero Y v hv
  have hG : (prefixFibre F coord k v).Nonempty := ⟨A.1,mem_filter.mpr ⟨A.2,hA⟩⟩
  have he := uniform_fibre_condition F hne coord k v hG
  change r = _ at he
  change (∑ i : Fin n, ((r.bitMean X i-m)*r.localEntropy X i +
    (r.independentLocalEntropy X i + (2*m-1)*r.sharedLocalEntropy X f hf i -
      2*r.bitMean X i*r.localEntropy X i)/2)) ≤ 0
  rw [he]
  simp_rw [FiniteLaw.bitMean_map,FiniteLaw.localEntropy_map,
    FiniteLaw.independentLocalEntropy_map,FiniteLaw.sharedLocalEntropy_map]
  exact actual_fibre_budget hF coord n k v hG hcoverage f hf m hm

def fibreBudgetValue (F : Family α) (coord : ℕ → α) (n k : ℕ) (v : BitWord k)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (m : ℝ) : ℝ :=
  if hne : (prefixFibre F coord k v).Nonempty then
    let G := prefixFibre F coord k v
    letI : Nonempty {A // A ∈ G} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ G}
    let X := fun (A : {A // A ∈ G}) => rowBits coord A.1
    ∑ i : Fin n, ((p.bitMean X i-m)*p.localEntropy X i +
      (p.independentLocalEntropy X i + (2*m-1)*p.sharedLocalEntropy X f hf i -
        2*p.bitMean X i*p.localEntropy X i)/2)
  else 0

theorem fibreBudgetValue_nonpos {F : Family α} (hF : UnionClosed F)
    (coord : ℕ → α) (n k : ℕ) (v : BitWord k)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) : fibreBudgetValue F coord n k v f hf m ≤ 0 := by
  unfold fibreBudgetValue
  split_ifs with hne
  · exact actual_fibre_budget hF coord n k v hne hcoverage f hf m hm
  · rfl

/-- Averaging actual fresh fibre protocols over the uniform input trace. The
response can be selected separately for every trace. -/
theorem actual_fibre_budget_average {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n k : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : BitWord k → ℕ → ℝ → ℝ) (hf : ∀ v i, AdmissibleResponse (f v i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    ((p.map (fun A => bitPrefix (rowBits coord) k A.1)).mean
      (fun v => fibreBudgetValue F coord n k v (f v) (hf v) m)) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  have h := (p.map (fun A => bitPrefix (rowBits coord) k A.1)).mean_mono
    (fun v => fibreBudgetValue_nonpos hF coord n k v hcoverage (f v) (hf v) m hm)
  simpa only [FiniteLaw.mean_const] using h

/-- The cut is uniform on all n+1 prefixes, including the empty and full cut. -/
theorem actual_fibre_budget_uniform_cuts {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : (k : Fin (n+1)) → BitWord k → ℕ → ℝ → ℝ)
    (hf : ∀ k v i, AdmissibleResponse (f k v i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    ((FiniteLaw.uniform (Fin (n+1))).mean fun k =>
      (p.map (fun A => bitPrefix (rowBits coord) k A.1)).mean fun v =>
        fibreBudgetValue F coord n k v (f k v) (hf k v) m) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  have h := (FiniteLaw.uniform (Fin (n+1))).mean_mono fun k =>
    actual_fibre_budget_average hF hne coord n k hcoverage (f k) (hf k) m hm
  simpa only [FiniteLaw.mean_const] using h

/-- The averaged fibre inequality on the original row space. -/
theorem conditioned_fibre_budget_average {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n k : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : BitWord k → ℕ → ℝ → ℝ) (hf : ∀ v i, AdmissibleResponse (f v i))
    (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
    let Y := fun (A : {A // A ∈ F}) => bitPrefix (rowBits coord) k A.1
    (p.map Y).mean (fun v => (p.conditionOr Y v).fibreProtocolBudget X (f v) (hf v) m n) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
  let Y := fun (A : {A // A ∈ F}) => bitPrefix (rowBits coord) k A.1
  change (∑ v, (p.map Y).mass v *
    (p.conditionOr Y v).fibreProtocolBudget X (f v) (hf v) m n) ≤ 0
  apply sum_nonpos
  intro v _
  by_cases hv : (p.map Y).mass v = 0
  · simp only [hv,zero_mul,le_refl]
  · apply mul_nonpos_of_nonneg_of_nonpos ((p.map Y).nonneg v)
    exact conditioned_fibre_budget hF hne coord n k v hcoverage (f v) (hf v) m hm hv

end Frankl
