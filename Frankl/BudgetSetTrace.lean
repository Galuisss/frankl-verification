import Frankl.BudgetBaselineProjection

/-! The fixed-trace proposition for an arbitrary set of observed elements. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

def notWordEquiv (k : ℕ) : BitWord k ≃ BitWord k where
  toFun w := fun j => !(w j)
  invFun w := fun j => !(w j)
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

def orWord {k : ℕ} (z : BitWord k × BitWord k) : BitWord k := fun j => z.1 j || z.2 j

theorem independent_and_complement {k : ℕ} (P : FiniteLaw (BitWord k)) :
    (((P.map (notWordEquiv k)).prod (P.map (notWordEquiv k))).map FiniteLaw.andWord) =
      (((P.prod P).map orWord).map (notWordEquiv k)) := by
  rw [← P.map_prod P (notWordEquiv k) (notWordEquiv k),FiniteLaw.map_map,FiniteLaw.map_map]
  congr 1
  funext w j
  simp [FiniteLaw.andWord,orWord,notWordEquiv,Bool.not_or]

variable {α : Type*} [DecidableEq α]

/-- A finite coordinate encoding of the usual presence trace on S. -/
def presenceTrace (S : Finset α) (A : Finset α) : BitWord S.card :=
  fun j => decide (((S.equivFin).symm j).1 ∈ A)

/-- Proposition (fixed) for every observed set S. The original family may use
an arbitrary ground type; only its actual support is appended to the trace. -/
theorem fixed_trace_bound {F : Family α} (hF : UnionClosed F) (hn : HasNonempty F) (S : Finset α) :
    letI : Nonempty F := ⟨⟨hn.nonempty.choose,hn.nonempty.choose_spec⟩⟩
    let p := FiniteLaw.uniform F
    let P := p.map (fun A => presenceTrace S A.1)
    let R := (P.prod P).map orWord
    baselineMean*FiniteLaw.traceGain P R ≤
      (maxFrequency F-cStar)*(Real.log F.card-P.entropy) := by
  classical
  have hne := hn.nonempty
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform F
  let P := p.map (fun A => presenceTrace S A.1)
  let T := support F
  obtain ⟨fallback,hfallback⟩ := hasNonempty_iff.mp hn
  let coord : ℕ → α := fun j =>
    if hj : j < S.card then ((S.equivFin).symm ⟨j,hj⟩).1
    else if ht : j-S.card < T.card then ((T.equivFin).symm ⟨j-S.card,ht⟩).1
    else fallback
  have hcov : ∀ i ∈ support F, ∃ j : Fin (S.card+T.card),coord j = i := by
    intro i hi
    let j := T.equivFin ⟨i,hi⟩
    refine ⟨⟨S.card+j,by omega⟩,?_⟩
    have hfirst : ¬S.card+j.val < S.card := by omega
    simp only [coord,dite_eq_right hfirst,Nat.add_sub_cancel_left,dite_eq_left j.isLt]
    change ((T.equivFin).symm ((T.equivFin) ⟨i,hi⟩)).1 = i
    simp only [Equiv.symm_apply_apply]
  have h := baseline_fixed_trace_bound hF hne coord
    (show S.card ≤ S.card+T.card from Nat.le_add_right _ _) hcov
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  have hP : p.map (bitPrefix X S.card) = P.map (notWordEquiv S.card) := by
    rw [FiniteLaw.map_map]
    congr 1
    funext A j
    have hj : coord j = ((S.equivFin).symm j).1 := by simp only [coord,dite_eq_left j.isLt]
    simp [bitPrefix,X,hj,presenceTrace,notWordEquiv]
  change baselineMean*FiniteLaw.traceGain
      (p.map (bitPrefix X S.card))
      (((p.map (bitPrefix X S.card)).prod (p.map (bitPrefix X S.card))).map FiniteLaw.andWord) ≤
        (maxFrequency F-cStar)*(Real.log F.card-(p.map (bitPrefix X S.card)).entropy) at h
  rw [hP,independent_and_complement,FiniteLaw.traceGain_map_equiv] at h
  rw [P.entropy_map_eq_of_injective (notWordEquiv S.card) (notWordEquiv S.card).injective] at h
  exact h

end Frankl
