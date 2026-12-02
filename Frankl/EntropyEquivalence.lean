import Frankl.EntropyWordFamily
import Frankl.EntropyStable

/-! Ordinary frequency bounds and entropy increase under arbitrary couplings. -/

noncomputable section
namespace Frankl

open Finset Filter
open scoped BigOperators Topology

namespace FiniteLaw
variable {α : Type*} [Fintype α] [DecidableEq α]

def Nonconstant (p : FiniteLaw α) : Prop :=
  ∃ a b, p.mass a ≠ 0 ∧ p.mass b ≠ 0 ∧ a ≠ b

def positiveSupport (p : FiniteLaw α) : Finset α := univ.filter (fun a => p.mass a ≠ 0)

@[simp] theorem mem_positiveSupport (p : FiniteLaw α) (a : α) :
    a ∈ p.positiveSupport ↔ p.mass a ≠ 0 := by simp [positiveSupport]

def positiveLaw (p : FiniteLaw α) : FiniteLaw p.positiveSupport where
  mass a := p.mass a.1
  nonneg a := p.nonneg a.1
  total := by
    classical
    rw [← sum_subtype p.positiveSupport (fun a => Iff.rfl) p.mass]
    rw [positiveSupport,sum_filter]
    convert p.total using 1
    apply sum_congr rfl
    intro a _
    by_cases ha : p.mass a = 0 <;> simp [ha]

theorem positiveLaw_map (p : FiniteLaw α) : p.positiveLaw.map (fun a => a.1) = p := by
  classical
  ext a
  rw [map_mass]
  by_cases ha : a ∈ p.positiveSupport
  · rw [sum_eq_single (⟨a,ha⟩ : p.positiveSupport)]
    · simp [positiveLaw]
    · intro b _ hne
      have hb : b.1 ≠ a := fun he => hne (Subtype.ext he)
      simp [hb]
    · simp
  · have hzero : p.mass a = 0 := by simpa only [mem_positiveSupport,not_not] using ha
    rw [hzero]
    apply sum_eq_zero
    intro b _
    have hb : b.1 ≠ a := fun he => ha (he ▸ b.2)
    simp [hb]

theorem positiveLaw_mass_pos (p : FiniteLaw α) (a : p.positiveSupport) : 0 < p.positiveLaw.mass a :=
  lt_of_le_of_ne (p.nonneg a.1) (Ne.symm ((p.mem_positiveSupport a.1).mp a.2))

end FiniteLaw

/-- Frequency bounds are indexed by finite ordinal ground sets. -/
def UniversalFrequencyBound (θ : ℝ) : Prop :=
  ∀ n : ℕ, ∀ F : Family (Fin n), UnionClosed F → HasNonempty F → θ ≤ maxFrequency F

theorem universal_frequency_on_finite {β : Type*} [Fintype β] [DecidableEq β]
    {θ : ℝ} (hθ : UniversalFrequencyBound θ) {F : Family β}
    (hF : UnionClosed F) (hn : HasNonempty F) : θ ≤ maxFrequency F := by
  have h := hθ (Fintype.card β) (mapFamily (Fintype.equivFin β) F)
    (hF.mapFamily _) (hn.mapFamily _)
  rwa [maxFrequency_mapFamily (Fintype.equivFin β).injective F] at h

theorem increasing_weight_frequency_bound {θ : ℝ} (hθ : UniversalFrequencyBound θ)
    (n : ℕ) (F : Family (Fin n)) (hF : UnionClosed F) (hn : HasNonempty F)
    (p : FiniteLaw F) (hp : Monotone p.mass) :
    ∃ i : Fin n, θ ≤ p.mean (fun A => FiniteLaw.bitValue (decide (i ∈ A.1))) := by
  classical
  by_contra hrare
  push_neg at hrare
  let row : F → Finset (Fin n) := Subtype.val
  let join : F → F → F := fun A B => ⟨A.1 ∪ B.1,hF A.2 B.2⟩
  have hjoin (A B : F) : row (join A B) = row A ∪ row B := rfl
  have hle (A B : F) : A ≤ join A B := by exact subset_union_left
  have hrow : ∃ A : F, (row A).Nonempty := by
    obtain ⟨A,hA,hne⟩ := hn
    exact ⟨⟨A,hA⟩,hne⟩
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin n, ∀ j : Fin k,
      (p.liftLaw k).mean (fun w => FiniteLaw.bitValue (decide (i ∈ row (w j)))) < θ := by
    apply eventually_all.mpr
    intro i
    exact p.liftLaw_columns_eventually_lt hp (fun A => decide (i ∈ row A)) θ (hrare i)
  obtain ⟨k,hk,hkpos⟩ := (hall.and (eventually_gt_atTop (0 : ℕ))).exists
  let S := FiniteLaw.upwardType (p.maxType k)
  have hS : S.Nonempty := by
    obtain ⟨⟨w,hw⟩⟩ := p.maxUpward_nonempty k
    exact ⟨w,hw⟩
  have hupper := upwardType_isUpper (p.maxType k)
  let G := wordFamily row S
  have hG : UnionClosed G := wordFamily_unionClosed row join hjoin hle S hupper
  have hGn : HasNonempty G := wordFamily_hasNonempty hkpos row join hjoin hle S hS hupper hrow
  have hbound := universal_frequency_on_finite hθ hG hGn
  obtain ⟨⟨j,i⟩,_,heq⟩ := exists_frequency_eq_max hGn
  have hsmall : frequency G (j,i) < θ := by
    rw [lifted_wordFamily_frequency p row Subtype.val_injective]
    exact hk i j
  linarith

/-- Nonconstant finite random sets whose columns are all strictly below θ
admit an entropy-increasing union coupling. -/
def StrictUnionEntropyProperty (θ : ℝ) : Prop :=
  ∀ n : ℕ, ∀ p : FiniteLaw (Finset (Fin n)), p.Nonconstant →
    (∀ i : Fin n, p.mean (fun A => FiniteLaw.bitValue (decide (i ∈ A))) < θ) →
    ∃ c : FiniteLaw.Coupling p p, p.entropy < (c.law.map (fun z => z.1 ∪ z.2)).entropy

theorem frequency_bound_implies_union_entropy {θ : ℝ} (hθ : UniversalFrequencyBound θ) :
    StrictUnionEntropyProperty θ := by
  classical
  intro n p hnc hrare
  by_contra hgain
  have hstable : p.StableUnderUnion := by
    intro c
    exact le_of_not_gt (fun h => hgain ⟨c,h⟩)
  obtain ⟨hclosed,hmono⟩ := p.stableUnderUnion_iff.mp hstable
  let F := p.positiveSupport
  have hF : UnionClosed F := by
    intro A hA B hB
    exact (p.mem_positiveSupport _).mpr (hclosed A B ((p.mem_positiveSupport _).mp hA)
      ((p.mem_positiveSupport _).mp hB))
  have hn : HasNonempty F := by
    obtain ⟨A,B,hA,hB,hAB⟩ := hnc
    by_cases hAe : A.Nonempty
    · exact ⟨A,(p.mem_positiveSupport _).mpr hA,hAe⟩
    · have hAz : A = ∅ := not_nonempty_iff_eq_empty.mp hAe
      have hBe : B.Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro hBz
        exact hAB (hAz.trans hBz.symm)
      exact ⟨B,(p.mem_positiveSupport _).mpr hB,hBe⟩
  have hpmono : Monotone p.positiveLaw.mass := by
    intro A B hAB
    exact hmono A.1 B.1 hAB ((p.mem_positiveSupport _).mp A.2) ((p.mem_positiveSupport _).mp B.2)
  obtain ⟨i,hi⟩ := increasing_weight_frequency_bound hθ n F hF hn p.positiveLaw hpmono
  have hm := p.positiveLaw.sum_map (fun A => A.1) (fun A => FiniteLaw.bitValue (decide (i ∈ A)))
  rw [p.positiveLaw_map] at hm
  have hsmall := hrare i
  change p.mean _ = p.positiveLaw.mean _ at hm
  rw [hm] at hsmall
  exact not_lt_of_ge hi hsmall

def uniformFamilyLaw {β : Type*} [Fintype β] [DecidableEq β]
    (F : Family β) (hne : F.Nonempty) : FiniteLaw (Finset β) :=
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  (FiniteLaw.uniform F).map (fun A => A.1)

theorem uniformFamilyLaw_mass {β : Type*} [Fintype β] [DecidableEq β]
    (F : Family β) (hne : F.Nonempty) (A : Finset β) :
    (uniformFamilyLaw F hne).mass A = if A ∈ F then (F.card : ℝ)⁻¹ else 0 := by
  exact FiniteLaw.uniform_finset_mass F ⟨⟨hne.choose,hne.choose_spec⟩⟩ A

theorem uniformFamilyLaw_presence_mean {β : Type*} [Fintype β] [DecidableEq β]
    (F : Family β) (hne : F.Nonempty) (i : β) :
    (uniformFamilyLaw F hne).mean (fun A => FiniteLaw.bitValue (decide (i ∈ A))) = frequency F i := by
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform F
  have hm := p.sum_map (fun A => A.1) (fun A => FiniteLaw.bitValue (decide (i ∈ A)))
  have hb := p.sum_map (fun A : F => decide (i ∈ A.1)) FiniteLaw.bitValue
  have hb' : (p.map (fun A => decide (i ∈ A.1))).mass true =
      p.mean (fun A => FiniteLaw.bitValue (decide (i ∈ A.1))) := by
    simpa [FiniteLaw.mean,FiniteLaw.bitValue,Fintype.sum_bool] using hb
  exact hm.trans (hb'.symm.trans (uniform_presence_probability F hne i))

theorem uniformFamilyLaw_stable {β : Type*} [Fintype β] [DecidableEq β]
    (F : Family β) (hne : F.Nonempty) (hF : UnionClosed F) : (uniformFamilyLaw F hne).StableUnderUnion := by
  classical
  let p := uniformFamilyLaw F hne
  have hcard : (F.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  have hs (A : Finset β) : p.mass A ≠ 0 ↔ A ∈ F := by
    rw [uniformFamilyLaw_mass]
    by_cases hA : A ∈ F <;> simp [hA,hcard]
  apply p.stableUnderUnion_of_increasing
  · intro A B hA hB
    exact (hs _).mpr (hF ((hs A).mp hA) ((hs B).mp hB))
  · intro A B _ hA hB
    have hAF := (hs A).mp hA
    have hBF := (hs B).mp hB
    change (uniformFamilyLaw F hne).mass A ≤ (uniformFamilyLaw F hne).mass B
    simp only [uniformFamilyLaw_mass,ite_eq_left hAF,ite_eq_left hBF,le_refl]

theorem union_entropy_implies_frequency_bound {θ : ℝ} (hθ : θ ≤ 1)
    (hentropy : StrictUnionEntropyProperty θ) : UniversalFrequencyBound θ := by
  classical
  intro n F hF hn
  by_contra hbound
  have hsmall : maxFrequency F < θ := lt_of_not_ge hbound
  have hne := hn.nonempty
  let p := uniformFamilyLaw F hne
  have hcard : 1 < F.card := by
    by_contra hcard
    have hc : F.card = 1 := by have hp := hne.card_pos; omega
    obtain ⟨A,hFA⟩ := card_eq_one.mp hc
    obtain ⟨B,hB,hBn⟩ := hn
    have hBA : B = A := by simpa only [hFA,mem_singleton] using hB
    obtain ⟨i,hi⟩ := hBn
    have his : i ∈ support F := mem_support.mpr ⟨B,hB,hi⟩
    have hf : frequency F i = 1 := by
      rw [hFA]
      have hiA : i ∈ A := hBA ▸ hi
      unfold frequency count
      rw [filter_eq_self.mpr (by
        intro C hC
        have hCA : C = A := mem_singleton.mp hC
        simpa only [hCA] using hiA)]
      norm_num
    have hm := frequency_le_maxFrequency his
    rw [hf] at hm
    linarith
  obtain ⟨A,hA,B,hB,hAB⟩ := one_lt_card.mp hcard
  have hpA : p.mass A ≠ 0 := by
    rw [uniformFamilyLaw_mass,ite_eq_left hA]
    exact inv_ne_zero (by exact_mod_cast hne.card_ne_zero)
  have hpB : p.mass B ≠ 0 := by
    rw [uniformFamilyLaw_mass,ite_eq_left hB]
    exact inv_ne_zero (by exact_mod_cast hne.card_ne_zero)
  have hnc : p.Nonconstant := ⟨A,B,hpA,hpB,hAB⟩
  have hrare (i : Fin n) : p.mean (fun A => FiniteLaw.bitValue (decide (i ∈ A))) < θ := by
    rw [uniformFamilyLaw_presence_mean]
    have hm : frequency F i ≤ maxFrequency F := by
      by_cases hi : i ∈ support F
      · exact frequency_le_maxFrequency hi
      · simpa only [frequency,count_eq_zero_of_not_mem hi,Nat.cast_zero,zero_div] using maxFrequency_nonneg F
    exact hm.trans_lt hsmall
  obtain ⟨c,hc⟩ := hentropy n p hnc hrare
  exact not_lt_of_ge ((uniformFamilyLaw_stable F hne hF) c) hc

/-- The standalone equivalence of ordinary union-closed frequency bounds and
strict entropy increase under arbitrary couplings of nonconstant finite sets. -/
theorem weighted_entropy_equivalence {θ : ℝ} (_hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1/2) :
    UniversalFrequencyBound θ ↔ StrictUnionEntropyProperty θ := by
  exact ⟨frequency_bound_implies_union_entropy,union_entropy_implies_frequency_bound (by linarith)⟩

end Frankl
