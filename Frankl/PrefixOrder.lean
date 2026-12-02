import Frankl.PrefixCore
import Frankl.PrefixPosterior

/-! Actual coordinate orders obtained from a pruned core and reversed deletions. -/

noncomputable section
namespace Frankl

open Finset

variable {α Ω : Type*} [DecidableEq α]

def coreTailCoordinate (G : Finset α) (L : List α) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (i : ℕ) : α :=
  if hi : i < G.card then ((G.equivFin).symm (σ ⟨i,hi⟩)).1
  else if ht : i-G.card < L.length then L.reverse[i-G.card]'(by simpa using ht)
  else fallback

@[simp] theorem coreTailCoordinate_core (G : Finset α) (L : List α) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (i : Fin G.card) :
    coreTailCoordinate G L fallback σ i = ((G.equivFin).symm (σ i)).1 := by
  simp only [coreTailCoordinate,dite_eq_left i.isLt]

@[simp] theorem coreTailCoordinate_tail (G : Finset α) (L : List α) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (i : Fin L.length) :
    coreTailCoordinate G L fallback σ (G.card+i) = L.reverse[i] := by
  have hn : ¬ G.card+i.val < G.card := by omega
  simp only [coreTailCoordinate,dite_eq_right hn,Nat.add_sub_cancel_left,
    dite_eq_left i.isLt,Fin.getElem_fin]

theorem coreTailCoordinate_covers (G S : Finset α) (L : List α) (fallback : α)
    (hpart : G ∪ L.toFinset = S) (σ : Equiv.Perm (Fin G.card)) :
    ∀ a ∈ S, ∃ i : Fin (G.card+L.length), coreTailCoordinate G L fallback σ i = a := by
  intro a ha
  rw [← hpart] at ha
  rcases mem_union.mp ha with ha | ha
  · let j := σ.symm (G.equivFin ⟨a,ha⟩)
    refine ⟨⟨j,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩,?_⟩
    have hj : (j : ℕ) < G.card := j.isLt
    simp [coreTailCoordinate,hj,j]
  · have hmem : a ∈ L.reverse := by simpa using List.mem_toFinset.mp ha
    obtain ⟨j,hj,hja⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < L.length := by simpa using hj
    refine ⟨⟨G.card+j,by omega⟩,?_⟩
    have he := coreTailCoordinate_tail G L fallback σ ⟨j,hj'⟩
    exact he.trans hja

variable [Fintype α] [Fintype Ω]

theorem coreTailCoordinate_core_entropy (p : FiniteLaw Ω) (X : Ω → α → Bool)
    {S G : Finset α} {L : List α} {z : ℝ}
    (h : Pruning (coordinateEntropy p X) z S G L) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (i : Fin G.card) :
    z ≤ p.localEntropy (fun ω j => X ω (coreTailCoordinate G L fallback σ j)) i := by
  apply core_prefix_entropy_ge p X z G h.core_stable
    (fun j : Fin i.val => coreTailCoordinate G L fallback σ j)
    (coreTailCoordinate G L fallback σ i)
  · rw [coreTailCoordinate_core]
    exact ((G.equivFin).symm (σ i)).2
  · intro j
    let j' : Fin G.card := ⟨j,lt_trans j.isLt i.isLt⟩
    have hj : coreTailCoordinate G L fallback σ j = ((G.equivFin).symm (σ j')).1 := by
      exact coreTailCoordinate_core G L fallback σ j'
    rw [hj,coreTailCoordinate_core]
    apply mem_erase.mpr
    refine ⟨?_,((G.equivFin).symm (σ j')).2⟩
    intro he
    have hs : σ j' = σ i := (G.equivFin).symm.injective (Subtype.ext he)
    have hjj : j' = i := σ.injective hs
    have hn := congrArg Fin.val hjj
    exact (Nat.ne_of_lt j.isLt) hn

theorem coreTailCoordinate_prefix_contains_core (G : Finset α) (L : List α) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (t : ℕ) :
    G ⊆ univ.image (fun j : Fin (G.card+t) => coreTailCoordinate G L fallback σ j) := by
  intro a ha
  let j := σ.symm (G.equivFin ⟨a,ha⟩)
  have hj : j.val < G.card+t := lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
  refine mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,?_⟩
  simp [coreTailCoordinate,j,j.isLt]

theorem coreTailCoordinate_prefix_contains_tail (G : Finset α) (L : List α) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (t : Fin L.length) :
    (L.drop (t.rev.val+1)).toFinset ⊆
      univ.image (fun j : Fin (G.card+t.val) => coreTailCoordinate G L fallback σ j) := by
  intro a ha
  have hre : t.rev.val+1 = L.length-t.val := by simp only [Fin.rev]; omega
  have hmem : a ∈ L.reverse.take t.val := by
    rw [List.take_reverse]
    simp only [List.mem_reverse]
    exact List.mem_toFinset.mp (hre ▸ ha)
  obtain ⟨j,hj,hja⟩ := List.mem_iff_getElem.mp hmem
  have hjt : j < t.val := lt_of_lt_of_le hj (List.length_take_le _ _)
  have hjL : j < L.length := hjt.trans t.isLt
  have hvalue : L.reverse[j]'(by simpa using hjL) = a := by
    simpa only [List.getElem_take] using hja
  refine mem_image.mpr ⟨⟨G.card+j,by omega⟩,mem_univ _,?_⟩
  exact (coreTailCoordinate_tail G L fallback σ ⟨j,hjL⟩).trans hvalue

theorem coreTailCoordinate_tail_entropy (p : FiniteLaw Ω) (X : Ω → α → Bool)
    {S G : Finset α} {L : List α} {z : ℝ}
    (h : Pruning (coordinateEntropy p X) z S G L) (fallback : α)
    (σ : Equiv.Perm (Fin G.card)) (t : Fin L.length) :
    p.localEntropy (fun ω j => X ω (coreTailCoordinate G L fallback σ j)) (G.card+t.val) < z := by
  let P := univ.image (fun j : Fin (G.card+t.val) => coreTailCoordinate G L fallback σ j)
  have hsub : G ∪ (L.drop (t.rev.val+1)).toFinset ⊆ P := by
    apply union_subset
    · exact coreTailCoordinate_prefix_contains_core G L fallback σ t.val
    · exact coreTailCoordinate_prefix_contains_tail G L fallback σ t
  have he : coreTailCoordinate G L fallback σ (G.card+t.val) = L[t.rev] := by
    rw [coreTailCoordinate_tail]
    simp only [Fin.getElem_fin,List.getElem_reverse,Fin.rev]
    congr 1
    omega
  have hm := coordinateEntropy_anti p X hsub (L[t.rev])
  have hs := h.removed_small t.rev
  change p.conditionalEntropyOf
    (fun ω => X ω (coreTailCoordinate G L fallback σ (G.card+t.val)))
    (fun ω (j : Fin (G.card+t.val)) => X ω (coreTailCoordinate G L fallback σ j)) < z
  rw [he,coordinateEntropy_prefix_eq]
  exact hm.trans_lt hs

end Frankl
