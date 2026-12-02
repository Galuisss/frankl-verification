import Frankl.PartitionIntervals

/-! Bernoulli weights of Reimer's disjoint intervals. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

def cubeWeight (U : Finset α) (s : ℝ) (S : Finset α) : ℝ :=
  s ^ S.card * (1 - s) ^ (U \ S).card

theorem sum_cubeWeight (U : Finset α) (s : ℝ) :
    ∑ S ∈ U.powerset, cubeWeight U s S = 1 := by
  calc
    _ = ∑ S ∈ U.powerset, s ^ S.card * (1 - s) ^ (U.card - S.card) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [cubeWeight, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
    _ = (s + (1 - s)) ^ U.card := Finset.sum_pow_mul_eq_add_pow _ _ _
    _ = 1 := by simp

theorem cubeWeight_nonneg (U : Finset α) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (S : Finset α) :
    0 ≤ cubeWeight U s S := mul_nonneg (pow_nonneg hs _) (pow_nonneg (sub_nonneg.mpr hs1) _)

theorem interval_union_injOn (C D : Finset α) :
    Set.InjOn (fun T => C ∪ T) (((D \ C).powerset) : Set (Finset α)) := by
  intro T hT V hV h
  have hTC := Finset.mem_powerset.mp hT
  have hVC := Finset.mem_powerset.mp hV
  ext i
  by_cases hi : i ∈ C
  · have hiT : i ∉ T := fun h => (Finset.mem_sdiff.mp (hTC h)).2 hi
    have hiV : i ∉ V := fun h => (Finset.mem_sdiff.mp (hVC h)).2 hi
    simp only [hiT, hiV]
  · have h' := Finset.ext_iff.mp h i
    simpa only [Finset.mem_union, hi, false_or] using h'

theorem rowInterval_eq_image {U C D : Finset α} (hCD : C ⊆ D) (hDU : D ⊆ U) :
    rowInterval U C D = ((D \ C).powerset).image (fun T => C ∪ T) := by
  ext S
  constructor
  · intro hS
    obtain ⟨hSU, hCS, hSD⟩ := Finset.mem_filter.mp hS
    have hT : S \ C ⊆ D \ C := by
      intro i hi
      obtain ⟨hiS, hiC⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hSD hiS, hiC⟩
    have heq : C ∪ (S \ C) = S := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    exact Finset.mem_image.mpr ⟨S \ C, Finset.mem_powerset.mpr hT, heq⟩
  · intro hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hTD : T ⊆ D := (Finset.mem_powerset.mp hT).trans Finset.sdiff_subset
    have hsub : C ∪ T ⊆ D := Finset.union_subset hCD hTD
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hDU), Finset.subset_union_left, hsub⟩

theorem interval_cubeWeight_factor {U C D T : Finset α} (hCD : C ⊆ D) (hDU : D ⊆ U)
    (hT : T ⊆ D \ C) (s : ℝ) :
    cubeWeight U s (C ∪ T) =
      (s ^ C.card * (1 - s) ^ (U \ D).card) * cubeWeight (D \ C) s T := by
  have hCT : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro i hiC hiT
    exact (Finset.mem_sdiff.mp (hT hiT)).2 hiC
  have hcomp : U \ (C ∪ T) = (U \ D) ∪ ((D \ C) \ T) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hiU, hn⟩
      by_cases hiD : i ∈ D
      · exact Or.inr ⟨⟨hiD, fun hiC => hn (Or.inl hiC)⟩, fun hiT => hn (Or.inr hiT)⟩
      · exact Or.inl ⟨hiU, hiD⟩
    · rintro (⟨hiU, hiD⟩ | ⟨⟨hiD, hiC⟩, hiT⟩)
      · exact ⟨hiU, by rintro (hiC | hiT); exact hiD (hCD hiC); exact hiD (Finset.mem_sdiff.mp (hT hiT)).1⟩
      · exact ⟨hDU hiD, by rintro (h | h); exact hiC h; exact hiT h⟩
  have hdis : Disjoint (U \ D) ((D \ C) \ T) := by
    apply Finset.disjoint_left.mpr
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi2).1).1
  unfold cubeWeight
  rw [hcomp, Finset.card_union_of_disjoint hCT, Finset.card_union_of_disjoint hdis, pow_add, pow_add]
  ring

/-- A Bernoulli interval has the expected mass of its forced-present and forced-absent bits. -/
theorem sum_interval_cubeWeight {U C D : Finset α} (hCD : C ⊆ D) (hDU : D ⊆ U) (s : ℝ) :
    ∑ S ∈ rowInterval U C D, cubeWeight U s S = s ^ C.card * (1 - s) ^ (U \ D).card := by
  rw [rowInterval_eq_image hCD hDU, Finset.sum_image (interval_union_injOn C D)]
  calc
    _ = ∑ T ∈ (D \ C).powerset,
        (s ^ C.card * (1 - s) ^ (U \ D).card) * cubeWeight (D \ C) s T := by
      apply Finset.sum_congr rfl
      intro T hT
      exact interval_cubeWeight_factor hCD hDU (Finset.mem_powerset.mp hT) s
    _ = (s ^ C.card * (1 - s) ^ (U \ D).card) * ∑ T ∈ (D \ C).powerset, cubeWeight (D \ C) s T :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [sum_cubeWeight]; ring

/-- The masses of all Reimer intervals sum to at most one. -/
theorem UnionClosed.reimer_interval_mass_le_one {F : Family α} (hF : UnionClosed F)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ C ∈ F, s ^ C.card * (1 - s) ^ (support F \ reimerMap F C).card ≤ 1 := by
  let U := support F
  let intervals := fun C => rowInterval U C (reimerMap F C)
  have hsub : F.biUnion intervals ⊆ U.powerset := by
    intro S hS
    obtain ⟨C, hC, hS⟩ := Finset.mem_biUnion.mp hS
    exact (Finset.mem_filter.mp hS).1
  have hsum : (∑ S ∈ F.biUnion intervals, cubeWeight U s S) ≤ ∑ S ∈ U.powerset, cubeWeight U s S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => cubeWeight_nonneg U hs hs1 S)
  rw [Finset.sum_biUnion hF.reimerIntervals_disjoint, sum_cubeWeight] at hsum
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro C hC
  have hmem : reimerMap F C ∈ reimerImage F := by
    rw [reimerImage_eq_image]
    exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
  exact (sum_interval_cubeWeight (reimerMap_subset hC) (reimerImage_on F _ hmem) s).symm

end Frankl
