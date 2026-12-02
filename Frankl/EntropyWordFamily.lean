import Frankl.EntropyLift
import Frankl.BudgetFrequency
import Frankl.RegularConstructions

/-! Encoding uniform upward-type word laws as ordinary union-closed families. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

def wordRow {k : ℕ} (row : α → Finset β) (w : Fin k → α) : Finset (Fin k × β) :=
  univ.biUnion (fun i => (row (w i)).image (fun b => (i,b)))

@[simp] theorem mem_wordRow {k : ℕ} (row : α → Finset β) (w : Fin k → α) (i : Fin k) (b : β) :
    (i,b) ∈ wordRow row w ↔ b ∈ row (w i) := by simp [wordRow]

theorem wordRow_injective {k : ℕ} (row : α → Finset β) (hinj : Function.Injective row) :
    Function.Injective (wordRow (k := k) row) := by
  intro v w h
  funext i
  apply hinj
  ext b
  exact (mem_wordRow row v i b).symm.trans ((Finset.ext_iff.mp h (i,b)).trans (mem_wordRow row w i b))

def wordFamily {k : ℕ} (row : α → Finset β) (S : Finset (Fin k → α)) : Family (Fin k × β) :=
  S.image (wordRow row)

def wordRowEquiv {k : ℕ} (row : α → Finset β) (hinj : Function.Injective row)
    (S : Finset (Fin k → α)) : S ≃ wordFamily row S :=
  Equiv.ofBijective (fun w => ⟨wordRow row w.1,mem_image.mpr ⟨w.1,w.2,rfl⟩⟩) (by
    constructor
    · intro v w h
      exact Subtype.ext (wordRow_injective row hinj (congrArg Subtype.val h))
    · intro A
      obtain ⟨w,hw,hwe⟩ := mem_image.mp A.2
      exact ⟨⟨w,hw⟩,Subtype.ext hwe⟩)

theorem wordFamily_frequency {k : ℕ} (row : α → Finset β) (hinj : Function.Injective row)
    (S : Finset (Fin k → α)) (hS : S.Nonempty) (i : Fin k) (b : β) :
    letI : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
    frequency (wordFamily row S) (i,b) =
      (FiniteLaw.uniform S).mean (fun w => FiniteLaw.bitValue (decide (b ∈ row (w.1 i)))) := by
  letI : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  have hG : (wordFamily row S).Nonempty := hS.image (wordRow row)
  letI : Nonempty (wordFamily row S) := ⟨⟨hG.choose,hG.choose_spec⟩⟩
  let e := wordRowEquiv row hinj S
  have hu := FiniteLaw.map_uniform_equiv e
  have hf := uniform_presence_probability (wordFamily row S) hG (i,b)
  rw [← hu,FiniteLaw.map_map] at hf
  have he : (fun A : wordFamily row S => decide ((i,b) ∈ A.1)) ∘ e =
      (fun w : S => decide (b ∈ row (w.1 i))) := by
    funext w
    change decide ((i,b) ∈ wordRow row w.1) = _
    simp
  rw [he] at hf
  have hm := (FiniteLaw.uniform S).sum_map (fun w : S => decide (b ∈ row (w.1 i))) FiniteLaw.bitValue
  have hm' : ((FiniteLaw.uniform S).map (fun w : S => decide (b ∈ row (w.1 i)))).mass true =
      (FiniteLaw.uniform S).mean (fun w => FiniteLaw.bitValue (decide (b ∈ row (w.1 i)))) := by
    simpa [FiniteLaw.mean,FiniteLaw.bitValue,Fintype.sum_bool] using hm
  exact hf.symm.trans hm'

variable [PartialOrder α]

theorem upwardType_isUpper {k : ℕ} (t : α → Fin (k+1)) :
    ∀ w ∈ FiniteLaw.upwardType t, ∀ v, w ≤ v → v ∈ FiniteLaw.upwardType t := by
  classical
  intro w hw v hwv
  obtain ⟨u,hu,huw⟩ := (mem_filter.mp hw).2
  exact mem_filter.mpr ⟨mem_univ _,⟨u,hu,huw.trans hwv⟩⟩

theorem wordFamily_unionClosed {k : ℕ} (row : α → Finset β) (join : α → α → α)
    (hjoin : ∀ a b, row (join a b) = row a ∪ row b)
    (hle : ∀ a b, a ≤ join a b) (S : Finset (Fin k → α))
    (hS : ∀ w ∈ S, ∀ v, w ≤ v → v ∈ S) : UnionClosed (wordFamily row S) := by
  intro A hA B hB
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hB
  let u := fun i => join (v i) (w i)
  have hu : u ∈ S := hS v hv u (fun i => hle _ _)
  refine mem_image.mpr ⟨u,hu,?_⟩
  ext z
  rcases z with ⟨i,b⟩
  simp [u,hjoin]

theorem wordFamily_hasNonempty {k : ℕ} (hk : 0 < k)
    (row : α → Finset β) (join : α → α → α)
    (hjoin : ∀ a b, row (join a b) = row a ∪ row b)
    (hle : ∀ a b, a ≤ join a b) (S : Finset (Fin k → α)) (hne : S.Nonempty)
    (hS : ∀ w ∈ S, ∀ v, w ≤ v → v ∈ S) (hrow : ∃ a, (row a).Nonempty) :
    HasNonempty (wordFamily row S) := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨a,b,hb⟩ := hrow
  let v := fun i => join (w i) a
  have hv : v ∈ S := hS w hw v (fun i => hle _ _)
  refine ⟨wordRow row v,mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  refine ⟨(⟨0,hk⟩,b),?_⟩
  simp only [mem_wordRow,v,hjoin,mem_union]
  exact Or.inr hb

theorem lifted_wordFamily_frequency (p : FiniteLaw α) (row : α → Finset β)
    (hinj : Function.Injective row) (k : ℕ) (i : Fin k) (b : β) :
    frequency (wordFamily row (FiniteLaw.upwardType (p.maxType k))) (i,b) =
      (p.liftLaw k).mean (fun w => FiniteLaw.bitValue (decide (b ∈ row (w i)))) := by
  obtain ⟨w,hw⟩ := p.maxUpward_nonempty k
  have hS : (FiniteLaw.upwardType (p.maxType k)).Nonempty := ⟨w,hw⟩
  have hf := wordFamily_frequency row hinj (FiniteLaw.upwardType (p.maxType k)) hS i b
  letI : Nonempty (FiniteLaw.upwardType (p.maxType k)) := p.maxUpward_nonempty k
  have hm := (FiniteLaw.uniform (FiniteLaw.upwardType (p.maxType k))).sum_map
    (fun w => w.1) (fun w => FiniteLaw.bitValue (decide (b ∈ row (w i))))
  exact hf.trans hm.symm

end Frankl
