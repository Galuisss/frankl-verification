import Frankl.BudgetFibre
import Frankl.PrefixPosterior

/-! Incidence frequencies are the means of the actual uniform absence bits. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem uniform_presence_probability (F : Family α) (hne : F.Nonempty) (i : α) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    ((FiniteLaw.uniform {A // A ∈ F}).map (fun A => decide (i ∈ A.1))).mass true =
      frequency F i := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  rw [FiniteLaw.uniform_map_mass]
  let e : {A : {A // A ∈ F} // decide (i ∈ A.1) = true} ≃
      {A // A ∈ F.filter (fun A => i ∈ A)} :=
    { toFun := fun A => ⟨A.1.1,mem_filter.mpr ⟨A.1.2,by simpa using A.2⟩⟩
      invFun := fun A => ⟨⟨A.1,(mem_filter.mp A.2).1⟩,by simpa using (mem_filter.mp A.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,frequency,count]

theorem uniform_absence_probability (F : Family α) (hne : F.Nonempty) (i : α) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    ((FiniteLaw.uniform {A // A ∈ F}).map (fun A => decide (i ∉ A.1))).mass true =
      1-frequency F i := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  have he : (p.map (fun A => decide (i ∈ A.1))).mass true +
      (p.map (fun A => decide (i ∉ A.1))).mass true = 1 := by
    simp only [FiniteLaw.map_mass]
    rw [← sum_add_distrib]
    convert p.total using 1
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A.1 <;> simp [hi]
  have hp := uniform_presence_probability F hne i
  change (p.map (fun A => decide (i ∈ A.1))).mass true = frequency F i at hp
  linarith

theorem uniform_regular_absence_mean {F : Family α} (hne : F.Nonempty)
    {b : ℝ} (hb : HasFrequency F b) (coord : ℕ → α) (i : ℕ)
    (hi : coord i ∈ support F) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    (FiniteLaw.uniform {A // A ∈ F}).bitMean (fun A => rowBits coord A.1) i = 1-b := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have he := uniform_absence_probability F hne (coord i)
  rw [hb _ hi] at he
  exact he

theorem uniform_absence_mean_lower (F : Family α) (hne : F.Nonempty)
    (coord : ℕ → α) (i : ℕ) (hi : coord i ∈ support F) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    1-maxFrequency F ≤
      (FiniteLaw.uniform {A // A ∈ F}).bitMean (fun A => rowBits coord A.1) i := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have he := uniform_absence_probability F hne (coord i)
  change (FiniteLaw.uniform {A // A ∈ F}).bitMean (fun A => rowBits coord A.1) i =
    1-frequency F (coord i) at he
  rw [he]
  linarith [frequency_le_maxFrequency hi]

/-- The numerical mean window applies to each original column independently. -/
theorem uniform_posterior_mean_ge_reference (F : Family α) (hne : F.Nonempty)
    (coord : ℕ → α) (i : ℕ) (hi : coord i ∈ support F)
    (s₀ : ℝ) (hmax : maxFrequency F ≤ 1-s₀+1/10^9) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    s₀-1/10^9 ≤ (FiniteLaw.uniform {A // A ∈ F}).mean
      ((FiniteLaw.uniform {A // A ∈ F}).posteriorValue (fun A => rowBits coord A.1) i) := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  rw [FiniteLaw.posteriorValue_mean]
  have he := uniform_absence_mean_lower F hne coord i hi
  linarith

end Frankl
