import Frankl.RegularTheorem

namespace Frankl
noncomputable section

/-- Ordinary frequency when individual members may be infinite sets. -/
def setFrequency {α : Type*} (F : Finset (Set α)) (x : α) : ℝ := by
  classical
  exact ((F.filter (fun A => x ∈ A)).card : ℝ) / F.card

/-- Passing to one representative of every incidence column preserves all
member distinctions, unions, and the frequency of the selected element. -/
theorem exists_setFrequency_ge_cUC {α : Type*} (F : Finset (Set α))
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hn : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ cUC ≤ setFrequency F x := by
  classical
  let col (x : α) : Finset ↥F := Finset.univ.filter (fun A => x ∈ A.val)
  let D := Set.range col
  let : Fintype D := Fintype.ofFinite _
  let rep (d : D) : α := d.property.choose
  have hrep (d : D) : col (rep d) = d.val := d.property.choose_spec
  let row (A : Set α) : Finset D := Finset.univ.filter (fun d => rep d ∈ A)
  have memrow (A : Set α) (d : D) : d ∈ row A ↔ rep d ∈ A := by simp [row]
  have hit (x : α) (A : Set α) (hA : A ∈ F) :
      rep ⟨col x, x, rfl⟩ ∈ A ↔ x ∈ A := by
    let d : D := ⟨col x, x, rfl⟩
    have H := Finset.ext_iff.mp (hrep d) (⟨A,hA⟩ : ↥F)
    simpa [d,col] using H
  have inj : Set.InjOn row F := by
    intro A hA B hB h
    ext x
    let d : D := ⟨col x,x,rfl⟩
    exact (hit x A hA).symm.trans <| (memrow A d).symm.trans <|
      (Finset.ext_iff.mp h d).trans <| (memrow B d).trans (hit x B hB)
  let G := F.image row
  have ug : UnionClosed G := by
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨A ∪ B,hu A hA B hB,?_⟩
    ext d
    simp [row]
  have ng : HasNonempty G := by
    obtain ⟨A,hA,x,hx⟩ := hn
    exact ⟨row A,Finset.mem_image_of_mem row hA,⟨⟨col x,x,rfl⟩,
      (memrow ..).mpr ((hit x A hA).mpr hx)⟩⟩
  obtain ⟨d,hd,he⟩ := exists_frequency_eq_max ng
  obtain ⟨a,ha,hda⟩ := mem_support.mp hd
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨rep d,⟨A,hA,(memrow ..).mp hda⟩,?_⟩
  have hg : G.card = F.card := Finset.card_image_of_injOn inj
  have hc : count G d = (F.filter (fun A => rep d ∈ A)).card := by
    unfold count G
    rw [Finset.filter_image]
    have hi : Set.InjOn row (F.filter (fun A => d ∈ row A)) :=
      inj.mono (by intro A hA;exact (Finset.mem_filter.mp hA).1)
    rw [Finset.card_image_of_injOn hi]
    congr 1
    ext A
    simp [memrow]
  calc cUC ≤ maxFrequency G := cUC_le_maxFrequency ug ng
       _ = frequency G d := he.symm
       _ = setFrequency F (rep d) := by rw [frequency,hc,hg]; rfl

/-- A target above every frequency of the original set family is a limit of
common frequencies of finite, separating, regular union-closed families. -/
theorem regular_frequency_limit_for_sets {α : Type*} (F : Finset (Set α))
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hn : ∃ A ∈ F, A.Nonempty)
    {b : ℝ} (hb : ∀ x : α, setFrequency F x ≤ b) (h₁ : b ≤ 1) :
    ∃ c : ℕ → ℝ, (∀ k, c k ∈ regularFrequencyValues) ∧
      Filter.Tendsto c Filter.atTop (nhds b) := by
  obtain ⟨x,_,hx⟩ := exists_setFrequency_ge_cUC F hu hn
  have h : b ∈ closure regularFrequencyValues := by
    rw [closure_regularFrequencyValues_eq]
    exact ⟨hx.trans (hb x),h₁⟩
  exact mem_closure_iff_seq_limit.mp h

end
end Frankl
