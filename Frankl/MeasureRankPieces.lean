import Frankl.MeasureRankKernel

/-! Borel measurability and boundedness of the finitely interpolated rank features. -/

noncomputable section

namespace Frankl

open Real Set MeasureTheory Certificate

theorem finite_cover_measurable_bounded {ι : Type*} [Fintype ι]
    (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) (hc : ∀ x, ∃ i, x ∈ s i)
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (f : ℝ → ℝ)
    (heq : ∀ i x, x ∈ s i → f x = g i x) :
    Measurable f ∧ ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C := by
  constructor
  · intro A hA
    have hpre : f ⁻¹' A = ⋃ i, s i ∩ (g i ⁻¹' A) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := hc x
        exact ⟨i, hi, by rwa [← heq i x hi]⟩
      · rintro ⟨i, hi, hx⟩
        rwa [heq i x hi]
    rw [hpre]
    exact MeasurableSet.iUnion (fun i => (hs i).inter ((hg i).measurable hA))
  · have hb : ∀ i, ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |g i x| ≤ C := by
      intro i
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hg i).abs.continuousOn
      exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩
    choose C hC using hb
    obtain ⟨M, hM⟩ := (finite_range C).bddAbove
    refine ⟨M, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := hc x
    rw [heq i x hi]
    exact (hC i x hx).trans (hM ⟨i, rfl⟩)

def rankSegmentSet (node : ℕ → ℝ) {n : ℕ} : Option (Fin n) → Set ℝ
  | none => (Icc (0:ℝ) 1)ᶜ
  | some j => Icc (node j.val) (node (j.val + 1))

theorem rankSegmentSet_measurable (node : ℕ → ℝ) {n : ℕ} :
    ∀ j : Option (Fin n), MeasurableSet (rankSegmentSet node j) := by
  intro j
  cases j
  · exact measurableSet_Icc.compl
  · exact measurableSet_Icc

theorem rankSegmentSet_cover (node : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (h0 : node 0 = 0) (h1 : node n = 1) : ∀ x, ∃ j : Option (Fin n), x ∈ rankSegmentSet node j := by
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · obtain ⟨j, hj, hl, hr⟩ := exists_bracketing_nodes node hn
      (by simpa only [h0] using hx.1) (by simpa only [h1] using hx.2)
    exact ⟨some ⟨j, hj⟩, hl, hr⟩
  · exact ⟨none, hx⟩

theorem rank_segment_unit (node : ℕ → ℝ) {n : ℕ}
    (hm : StrictMono (fun j : Fin (n+1) => node j.val)) (h0 : node 0 = 0) (h1 : node n = 1)
    (j : Fin n) {x : ℝ} (hx : x ∈ Icc (node j.val) (node (j.val + 1))) : x ∈ Icc (0:ℝ) 1 := by
  have hl : 0 ≤ node j.val := by
    have h := hm.monotone (show (⟨0, by omega⟩ : Fin (n+1)) ≤ ⟨j.val, by omega⟩ by simp)
    simpa only [h0] using h
  have hr : node (j.val + 1) ≤ 1 := by
    have h := hm.monotone (show (⟨j.val + 1, by omega⟩ : Fin (n+1)) ≤ ⟨n, by omega⟩ by change j.val + 1 ≤ n; omega)
    simpa only [h1] using h
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

theorem rank_segment_width (node : ℕ → ℝ) {n : ℕ}
    (hm : StrictMono (fun j : Fin (n+1) => node j.val)) (j : Fin n) : node j.val < node (j.val + 1) :=
  hm (show (⟨j.val, by omega⟩ : Fin (n+1)) < ⟨j.val + 1, by omega⟩ by change j.val < j.val + 1; omega)

theorem earlyPotential_measurable_bounded : Measurable earlyPotential ∧
    ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |earlyPotential x| ≤ C := by
  let g : Option (Fin 38) → ℝ → ℝ := fun j x => match j with
    | none => 0
    | some j => potentialOn j.val ((x - potentialX j.val) / (potentialX (j.val + 1) - potentialX j.val))
  refine finite_cover_measurable_bounded (rankSegmentSet potentialX) (rankSegmentSet_measurable _)
    (rankSegmentSet_cover potentialX (by decide : 0 < 38) potential_endpoints.1 potential_endpoints.2) g ?_ earlyPotential ?_
  · intro j
    cases j
    · exact continuous_const
    · dsimp [g, potentialOn, earlyValue]
      fun_prop
  · intro j x hx
    cases j with
    | none =>
      change x ∉ Icc (0:ℝ) 1 at hx
      simp only [earlyPotential, dite_eq_right hx, g]
    | some j =>
      have hu := rank_segment_unit potentialX potentialX_strictMono potential_endpoints.1 potential_endpoints.2 j hx
      have hp := knot_parameter (rank_segment_width potentialX potentialX_strictMono j) hx
      exact early_on_segment hu j.isLt hp.1 hp.2

theorem tableAmplitude_measurable_bounded : Measurable tableAmplitude ∧
    ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |tableAmplitude x| ≤ C := by
  have h0 : nodeX 0 = 0 := by norm_num [nodeX, nodeData]
  have h1 : nodeX 58 = 1 := by norm_num [nodeX, nodeData]
  let c : ℝ := (FiniteLaw.uniform (Fin 59)).mean (fun j => nodeT j)
  let g : Option (Fin 58) → ℝ → ℝ := fun j x => match j with
    | none => c
    | some j => blend ((x - nodeX j.val) / (nodeX (j.val + 1) - nodeX j.val)) (nodeT j.val) (nodeT (j.val + 1))
  refine finite_cover_measurable_bounded (rankSegmentSet nodeX) (rankSegmentSet_measurable _)
    (rankSegmentSet_cover nodeX (by decide : 0 < 58) h0 h1) g ?_ tableAmplitude ?_
  · intro j
    cases j
    · exact continuous_const
    · dsimp [g, blend]
      fun_prop
  · intro j x hx
    cases j with
    | none =>
      change x ∉ Icc (0:ℝ) 1 at hx
      unfold tableAmplitude tableRounding
      simp only [dite_eq_right hx]
      rfl
    | some j =>
      have hu := rank_segment_unit nodeX nodeX_strictMono h0 h1 j hx
      have hp := knot_parameter (rank_segment_width nodeX nodeX_strictMono j) hx
      exact table_on_segment hu j.isLt hp.1 hp.2

end Frankl
