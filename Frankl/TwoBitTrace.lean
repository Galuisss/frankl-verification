import Frankl.TwoBitFamily
import Frankl.BudgetSetTrace

/-! Transport the arbitrary-set trace inequality to the ordered two-bit law. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Evaluate a two-element trace at the selected elements, in the chosen order. -/
def pairWordEquiv (i j : α) (hij : i ≠ j) : BitWord ({i, j} : Finset α).card ≃ TwoBit := by
  let S : Finset α := {i, j}
  let a : S := ⟨i, by simp [S]⟩
  let b : S := ⟨j, by simp [S]⟩
  refine {
    toFun := fun w => (w (S.equivFin a), w (S.equivFin b))
    invFun := fun z r => if ((S.equivFin).symm r).val = i then z.1 else z.2
    left_inv := ?_
    right_inv := ?_ }
  · intro w
    funext r
    let c : S := (S.equivFin).symm r
    have hc : c.val = i ∨ c.val = j := by simpa only [S, Finset.mem_insert, Finset.mem_singleton] using c.property
    rcases hc with hci | hcj
    · have hca : c = a := Subtype.ext hci
      have hr : r = S.equivFin a := by
        have h := congrArg S.equivFin hca
        simpa only [c, Equiv.apply_symm_apply] using h
      change (if c.val = i then w (S.equivFin a) else w (S.equivFin b)) = w r
      rw [ite_eq_left hci, hr]
    · have hcb : c = b := Subtype.ext hcj
      have hci : c.val ≠ i := fun h => hij (h.symm.trans hcj)
      have hr : r = S.equivFin b := by
        have h := congrArg S.equivFin hcb
        simpa only [c, Equiv.apply_symm_apply] using h
      change (if c.val = i then w (S.equivFin a) else w (S.equivFin b)) = w r
      rw [ite_eq_right hci, hr]
  · intro z
    obtain ⟨x, y⟩ := z
    apply Prod.ext <;> simp [a, b, hij, hij.symm]

theorem pairWordEquiv_presence (i j : α) (hij : i ≠ j) (A : Finset α) :
    pairWordEquiv i j hij (presenceTrace {i, j} A) = presencePair i j A := by
  simp [pairWordEquiv, presenceTrace, presencePair]

theorem pairWordEquiv_or (i j : α) (hij : i ≠ j)
    (z : BitWord ({i, j} : Finset α).card × BitWord ({i, j} : Finset α).card) :
    pairWordEquiv i j hij (orWord z) = twoBitOr (pairWordEquiv i j hij z.1, pairWordEquiv i j hij z.2) := rfl

theorem pairWord_union_map (i j : α) (hij : i ≠ j) (P : FiniteLaw (BitWord ({i, j} : Finset α).card)) :
    (((P.prod P).map orWord).map (pairWordEquiv i j hij)) =
      (((P.map (pairWordEquiv i j hij)).prod (P.map (pairWordEquiv i j hij))).map twoBitOr) := by
  rw [← P.map_prod P (pairWordEquiv i j hij) (pairWordEquiv i j hij), FiniteLaw.map_map, FiniteLaw.map_map]
  congr 1

/-- The fixed-trace proposition for the actual ordered presence pair. -/
theorem twoBit_family_fixed_trace_bound {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (i j : α) (hij : i ≠ j) :
    let P := twoBitTrace F hn.nonempty i j
    baselineMean * FiniteLaw.traceGain P ((P.prod P).map twoBitOr) ≤
      (maxFrequency F - cStar) * (Real.log F.card - P.entropy) := by
  letI : Nonempty F := ⟨⟨hn.nonempty.choose, hn.nonempty.choose_spec⟩⟩
  let U := FiniteLaw.uniform F
  let P := U.map (fun A => presenceTrace {i, j} A.val)
  let T := twoBitTrace F hn.nonempty i j
  let e := pairWordEquiv i j hij
  have hmap : P.map e = T := by
    rw [FiniteLaw.map_map]
    congr 1
    funext A
    exact pairWordEquiv_presence i j hij A.val
  have hg : FiniteLaw.traceGain P ((P.prod P).map orWord) =
      FiniteLaw.traceGain T ((T.prod T).map twoBitOr) := by
    have h := FiniteLaw.traceGain_map_equiv P ((P.prod P).map orWord) e
    rw [pairWord_union_map, hmap] at h
    exact h.symm
  have he : P.entropy = T.entropy := by
    have h := P.entropy_map_eq_of_injective e e.injective
    rw [hmap] at h
    exact h.symm
  have h := fixed_trace_bound hu hn ({i, j} : Finset α)
  change baselineMean * FiniteLaw.traceGain P ((P.prod P).map orWord) ≤
    (maxFrequency F - cStar) * (Real.log F.card - P.entropy) at h
  rw [hg, he] at h
  exact h

end Frankl
