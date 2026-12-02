import Frankl.EntropyFinite

/-! Deleting coordinates of small conditional entropy. -/

noncomputable section
namespace Frankl

open Finset

variable {α Ω : Type*} [DecidableEq α]

/-- A deletion certificate records the actual remaining set at every step. -/
inductive Pruning (cost : Finset α → α → ℝ) (z : ℝ) :
    Finset α → Finset α → List α → Prop
  | stop (S : Finset α) (stable : ∀ i ∈ S, z ≤ cost (S.erase i) i) :
      Pruning cost z S S []
  | step {S G : Finset α} {L : List α} (i : α) (hi : i ∈ S)
      (small : cost (S.erase i) i < z) (next : Pruning cost z (S.erase i) G L) :
      Pruning cost z S G (i :: L)

theorem exists_pruning (cost : Finset α → α → ℝ) (z : ℝ) (S : Finset α) :
    ∃ G L, Pruning cost z S G L := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hstable : ∀ i ∈ S, z ≤ cost (S.erase i) i
    · exact ⟨S,[],Pruning.stop S hstable⟩
    · push_neg at hstable
      obtain ⟨i,hi,hsmall⟩ := hstable
      have hcard : (S.erase i).card < n := by rw [← hn]; exact card_erase_lt_of_mem hi
      obtain ⟨G,L,hG⟩ := ih _ hcard (S.erase i) rfl
      exact ⟨G,i::L,Pruning.step i hi hsmall hG⟩

namespace Pruning

variable {cost : Finset α → α → ℝ} {z : ℝ} {S G : Finset α} {L : List α}

theorem core_subset (h : Pruning cost z S G L) : G ⊆ S := by
  induction h with
  | stop => exact fun _ h => h
  | step i hi hs hn ih => exact fun j hj => (mem_erase.mp (ih hj)).2

theorem core_stable (h : Pruning cost z S G L) : ∀ i ∈ G, z ≤ cost (G.erase i) i := by
  induction h with
  | stop _ hs => exact hs
  | step _ _ _ _ ih => exact ih

theorem partition (h : Pruning cost z S G L) : G ∪ L.toFinset = S := by
  induction h with
  | stop => simp
  | @step S G L i hi hs hn ih =>
    simp only [List.toFinset_cons, union_insert]
    rw [ih, insert_erase hi]

theorem list_subset (h : Pruning cost z S G L) : L.toFinset ⊆ S := by
  rw [← h.partition]
  exact subset_union_right

theorem disjoint (h : Pruning cost z S G L) : Disjoint G L.toFinset := by
  induction h with
  | stop => simp
  | @step S G L i hi hs hn ih =>
    simp only [List.toFinset_cons, disjoint_insert_right]
    exact ⟨fun hmem => (mem_erase.mp (hn.core_subset hmem)).1 rfl,ih⟩

theorem nodup (h : Pruning cost z S G L) : L.Nodup := by
  induction h with
  | stop => simp
  | @step S G L i hi hs hn ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro himem
    exact (mem_erase.mp (hn.list_subset (List.mem_toFinset.mpr himem))).1 rfl

theorem removed_small (h : Pruning cost z S G L) (j : Fin L.length) :
    cost (G ∪ (L.drop (j+1)).toFinset) L[j] < z := by
  induction h with
  | stop => exact Fin.elim0 j
  | @step S G L i hi hs hn ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [Fin.getElem_fin,Fin.val_zero, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, List.getElem_cons_zero, hn.partition] using hs
    · simpa only [Fin.getElem_fin,Fin.val_succ, Nat.add_assoc, List.drop_succ_cons,
        List.getElem_cons_succ] using ih j

end Pruning

variable [Fintype α] [Fintype Ω]

def coordinateObservation (X : Ω → α → Bool) (S : Finset α) (ω : Ω) : α → Bool :=
  fun i => if i ∈ S then X ω i else false

def coordinateEntropy (p : FiniteLaw Ω) (X : Ω → α → Bool) (S : Finset α) (i : α) : ℝ :=
  p.conditionalEntropyOf (fun ω => X ω i) (coordinateObservation X S)

theorem coordinateEntropy_anti (p : FiniteLaw Ω) (X : Ω → α → Bool)
    {S T : Finset α} (hST : S ⊆ T) (i : α) :
    coordinateEntropy p X T i ≤ coordinateEntropy p X S i := by
  let mask : (α → Bool) → (α → Bool) := fun f j => if j ∈ S then f j else false
  have hm : mask ∘ coordinateObservation X T = coordinateObservation X S := by
    funext ω j
    by_cases hj : j ∈ S
    · simp [mask,coordinateObservation,hj,hST hj]
    · simp [mask,coordinateObservation,hj]
  have h := p.conditionalEntropyOf_anti (fun ω => X ω i) (coordinateObservation X T) mask
  rwa [hm] at h

/-- An ordered observation and the set of its coordinate indices carry exactly
the same information, including when an index is repeated. -/
theorem coordinateEntropy_prefix_eq (p : FiniteLaw Ω) (X : Ω → α → Bool)
    {k : ℕ} (c : Fin k → α) (i : α) :
    p.conditionalEntropyOf (fun ω => X ω i) (fun ω j => X ω (c j)) =
      coordinateEntropy p X (univ.image c) i := by
  classical
  let S := univ.image c
  let Y : Ω → (Fin k → Bool) := fun ω j => X ω (c j)
  let decode : (Fin k → Bool) → (α → Bool) :=
    fun v a => if h : ∃ j, c j = a then v h.choose else false
  have hd : decode ∘ Y = coordinateObservation X S := by
    funext ω a
    by_cases ha : ∃ j, c j = a
    · have hmem : a ∈ S := mem_image.mpr ⟨ha.choose,mem_univ _,ha.choose_spec⟩
      simp [decode,Y,coordinateObservation,hmem,ha,ha.choose_spec]
    · have hmem : a ∉ S := by simpa [S] using ha
      simp [decode,coordinateObservation,hmem,ha]
  let encode : (α → Bool) → (Fin k → Bool) := fun v j => v (c j)
  have he : encode ∘ coordinateObservation X S = Y := by
    funext ω j
    simp [encode,coordinateObservation,Y,S]
  apply le_antisymm
  · have h := p.conditionalEntropyOf_anti (fun ω => X ω i) Y decode
    rwa [hd] at h
  · have h := p.conditionalEntropyOf_anti (fun ω => X ω i) (coordinateObservation X S) encode
    rwa [he] at h

theorem core_prefix_entropy_ge (p : FiniteLaw Ω) (X : Ω → α → Bool)
    (z : ℝ) (G : Finset α) (stable : ∀ i ∈ G, z ≤ coordinateEntropy p X (G.erase i) i)
    {k : ℕ} (c : Fin k → α) (i : α) (hi : i ∈ G)
    (hc : ∀ j, c j ∈ G.erase i) :
    z ≤ p.conditionalEntropyOf (fun ω => X ω i) (fun ω j => X ω (c j)) := by
  rw [coordinateEntropy_prefix_eq]
  apply (stable i hi).trans
  apply coordinateEntropy_anti
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact hc j

/-- Every earlier observation inside the core leaves at least the threshold
entropy. A removed bit has small entropy given the core and later removals. -/
theorem entropy_core_decomposition (p : FiniteLaw Ω) (X : Ω → α → Bool) (z : ℝ)
    (S : Finset α) :
    ∃ (G : Finset α) (L : List α), G ⊆ S ∧ G ∪ L.toFinset = S ∧ Disjoint G L.toFinset ∧ L.Nodup ∧
      (∀ i ∈ G, ∀ T ⊆ G.erase i, z ≤ coordinateEntropy p X T i) ∧
      (∀ j : Fin L.length,
        coordinateEntropy p X (G ∪ (L.drop (j+1)).toFinset) L[j] < z) := by
  obtain ⟨G,L,h⟩ := exists_pruning (coordinateEntropy p X) z S
  refine ⟨G,L,h.core_subset,h.partition,h.disjoint,h.nodup,?_,h.removed_small⟩
  intro i hi T hT
  exact (h.core_stable i hi).trans (coordinateEntropy_anti p X hT i)

end Frankl
