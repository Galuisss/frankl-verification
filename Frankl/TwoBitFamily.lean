import Frankl.TwoBitLoss
import Frankl.BaselineBound
import Frankl.RegularAlmost

/-! Select the two actual incidence columns used in the fixed-trace bound. -/

noncomputable section

namespace Frankl

open Real Finset

variable {α : Type*} [DecidableEq α]

def absentFibre (F : Family α) (i : α) : Family α := F.filter fun A => i ∉ A

theorem UnionClosed.absentFibre {F : Family α} (hF : UnionClosed F) (i : α) :
    UnionClosed (Frankl.absentFibre F i) := by
  intro A hA B hB
  obtain ⟨hA, hiA⟩ := mem_filter.mp hA
  obtain ⟨hB, hiB⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨hF hA hB, by simp only [mem_union, not_or]; exact ⟨hiA, hiB⟩⟩

theorem absentFibre_card_add_count (F : Family α) (i : α) :
    (absentFibre F i).card + count F i = F.card := by
  have h := card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
  unfold absentFibre count
  omega

theorem absentFibre_ratio (F : Family α) (hn : F.Nonempty) (i : α) :
    ((absentFibre F i).card : ℝ) / F.card = 1 - frequency F i := by
  have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have hnat := absentFibre_card_add_count F i
  have hreal : ((absentFibre F i).card : ℝ) + count F i = F.card := by exact_mod_cast hnat
  unfold frequency
  apply eq_sub_iff_add_eq.mpr
  rw [← add_div, hreal, div_self hN]

theorem hasNonempty_of_one_lt_card {G : Family α} (hG : 1 < G.card) : HasNonempty G := by
  obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp hG
  by_cases he : A = ∅
  · refine ⟨B, hB, nonempty_iff_ne_empty.mpr ?_⟩
    intro heB
    exact hne (he.trans heB.symm)
  · exact ⟨A, hA, nonempty_iff_ne_empty.mpr he⟩

theorem absentFibre_hasNonempty {F : Family α} (hn : HasNonempty F)
    (hp : maxFrequency F ≤ 2/5) {i : α} (hi : i ∈ support F) : HasNonempty (absentFibre F i) := by
  have hN := card_ge_two_of_maxFrequency_lt_one hn (hp.trans_lt (by norm_num : (2/5 : ℝ) < 1))
  have hNreal : (2 : ℝ) ≤ F.card := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < F.card := by exact_mod_cast hn.nonempty.card_pos
  have hfreq := (frequency_le_maxFrequency hi).trans hp
  have hcount : (count F i : ℝ) ≤ (2/5 : ℝ) * F.card := (div_le_iff₀ hNpos).mp hfreq
  have hsum : ((absentFibre F i).card : ℝ) + count F i = F.card := by
    exact_mod_cast absentFibre_card_add_count F i
  apply hasNonempty_of_one_lt_card
  by_contra h
  have hle : (absentFibre F i).card ≤ 1 := Nat.le_of_not_gt h
  have hleR : ((absentFibre F i).card : ℝ) ≤ 1 := by exact_mod_cast hle
  nlinarith

def presencePair (i j : α) (A : Finset α) : TwoBit := (decide (i ∈ A), decide (j ∈ A))

def twoBitTrace (F : Family α) (hn : F.Nonempty) (i j : α) : FiniteLaw TwoBit := by
  letI : Nonempty F := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  exact (FiniteLaw.uniform F).map (fun A => presencePair i j A.val)

theorem twoBitTrace_mass (F : Family α) (hn : F.Nonempty) (i j : α) (z : TwoBit) :
    (twoBitTrace F hn i j).mass z = ((F.filter fun A => presencePair i j A = z).card : ℝ) / F.card := by
  letI : Nonempty F := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  rw [twoBitTrace, FiniteLaw.uniform_map_mass]
  let e : {A : F // presencePair i j A.val = z} ≃ (F.filter fun A => presencePair i j A = z) :=
    { toFun := fun A => ⟨A.val.val, mem_filter.mpr ⟨A.val.property, A.property⟩⟩
      invFun := fun A => ⟨⟨A.val, (mem_filter.mp A.property).1⟩, (mem_filter.mp A.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem twoBitTrace_mass_pos {F : Family α} (hn : F.Nonempty) (i j : α) (z : TwoBit)
    {A : Finset α} (hA : A ∈ F) (hAz : presencePair i j A = z) :
    0 < (twoBitTrace F hn i j).mass z := by
  rw [twoBitTrace_mass]
  apply div_pos
  · exact_mod_cast card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hAz⟩⟩
  · exact_mod_cast hn.card_pos

theorem twoBitTrace_fst (F : Family α) (hn : F.Nonempty) (i j : α) :
    ((twoBitTrace F hn i j).map Prod.fst).mass true = frequency F i := by
  letI : Nonempty F := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  rw [twoBitTrace, FiniteLaw.map_map]
  exact uniform_presence_probability F hn i

theorem twoBitTrace_snd (F : Family α) (hn : F.Nonempty) (i j : α) :
    ((twoBitTrace F hn i j).map Prod.snd).mass true = frequency F j := by
  letI : Nonempty F := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  rw [twoBitTrace, FiniteLaw.map_map]
  exact uniform_presence_probability F hn j

theorem twoBitTrace_false_true {F : Family α} (hn : F.Nonempty) {i : α}
    (hG : (absentFibre F i).Nonempty) (j : α) :
    (twoBitTrace F hn i j).mass (false, true) = (1 - frequency F i) * frequency (absentFibre F i) j := by
  rw [twoBitTrace_mass]
  have heq : F.filter (fun A => presencePair i j A = (false, true)) =
      (absentFibre F i).filter (fun A => j ∈ A) := by
    ext A
    simp [presencePair, absentFibre, and_assoc]
  rw [heq, ← absentFibre_ratio F hn i]
  change (count (absentFibre F i) j : ℝ) / F.card = _
  unfold frequency
  have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have hGN : ((absentFibre F i).card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  field_simp

/-- Every two-bit law is determined by its marginals and the 11-cell. -/
theorem twoBit_parameterization (P : FiniteLaw TwoBit) (p t : ℝ)
    (hp : (P.map Prod.fst).mass true = p) (ht : (P.map Prod.snd).mass true = t) :
    ∀ z, P.mass z = twoBitCell p t (P.mass (true, true) - p * t) z := by
  have htotal := P.total
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at htotal
  simp [FiniteLaw.map_mass, Fintype.sum_prod_type, Fintype.sum_bool] at hp ht
  rintro ⟨a, b⟩
  cases a <;> cases b <;> dsimp [twoBitCell] <;> nlinarith only [htotal, hp, ht]

/-- The pair chosen in the absent fibre has a positive full table and the required covariance bounds. -/
theorem exists_twoBit_pair {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (hp : maxFrequency F ≤ 2/5) :
    ∃ i ∈ support F, ∃ j ∈ support F, i ≠ j ∧
      ∃ t δ : ℝ, frequency F i = maxFrequency F ∧ frequency F j = t ∧
        cStar * (1 - maxFrequency F) ≤ t ∧ t ≤ maxFrequency F ∧
        δ ≤ (1 - maxFrequency F) * (t - cStar) ∧
        (∀ z, (twoBitTrace F hn.nonempty i j).mass z = twoBitCell (maxFrequency F) t δ z) ∧
        (∀ z, 0 < twoBitCell (maxFrequency F) t δ z) := by
  obtain ⟨i, hi, hpi⟩ := exists_frequency_eq_max hn
  let G := absentFibre F i
  have huG : UnionClosed G := hu.absentFibre i
  have hnG : HasNonempty G := absentFibre_hasNonempty hn hp hi
  obtain ⟨j, hj, haj⟩ := exists_frequency_eq_max hnG
  have ha : cStar ≤ frequency G j := by
    rw [haj]
    exact cStar_le_cUC.trans (cUC_le_maxFrequency huG hnG)
  obtain ⟨A, hAG, hjA⟩ := mem_support.mp hj
  have hAF := (mem_filter.mp hAG).1
  have hiA := (mem_filter.mp hAG).2
  have hjF : j ∈ support F := mem_support.mpr ⟨A, hAF, hjA⟩
  have hij : i ≠ j := by intro h; exact hiA (h ▸ hjA)
  let p := maxFrequency F
  let t := frequency F j
  let P := twoBitTrace F hn.nonempty i j
  let δ := P.mass (true, true) - p * t
  have hp0 : 0 < p := frequency_pos hi |>.trans_eq hpi
  have hp1 : p < 1 := hp.trans_lt (by norm_num : (2/5 : ℝ) < 1)
  have htP : (P.map Prod.snd).mass true = t := twoBitTrace_snd F hn.nonempty i j
  have hpP : (P.map Prod.fst).mass true = p := (twoBitTrace_fst F hn.nonempty i j).trans hpi
  have htable : ∀ z, P.mass z = twoBitCell p t δ z := twoBit_parameterization P p t hpP htP
  have hft : P.mass (false, true) = (1 - p) * frequency G j := by
    simpa only [hpi] using twoBitTrace_false_true hn.nonempty hnG.nonempty j
  have hc := twoBit_constant_bounds.1
  have ha0 : 0 < frequency G j := by linarith
  have hft0 : 0 < P.mass (false, true) := by rw [hft]; exact mul_pos (sub_pos.mpr hp1) ha0
  have htp : t ≤ p := frequency_le_maxFrequency hjF
  have htc : cStar * (1 - p) ≤ t := by
    have hp11 := P.nonneg (true, true)
    have h1 := htable (false, true)
    have h2 := htable (true, true)
    dsimp [twoBitCell] at h1 h2
    have hprod := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp1.le)
    nlinarith only [h1, h2, hft, hp11, hprod]
  have hδ : δ ≤ (1 - p) * (t - cStar) := by
    have h := htable (false, true)
    dsimp [twoBitCell] at h
    have hprod := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp1.le)
    nlinarith only [h, hft, hprod]
  obtain ⟨B, hBF, hiB⟩ := mem_support.mp hi
  have h11 : 0 < P.mass (true, true) := by
    apply twoBitTrace_mass_pos hn.nonempty i j (true, true) (hu hBF hAF)
    simp [presencePair, hiB, hjA]
  have hcell : ∀ z, 0 < twoBitCell p t δ z := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · have h0 := htable (false, false)
      have h1 := htable (true, true)
      dsimp [twoBitCell] at h0 h1 ⊢
      nlinarith only [h0, h1, h11, hp, htp]
    · exact (htable (false, true)) ▸ hft0
    · have h0 := htable (true, false)
      have h1 := htable (false, true)
      dsimp [twoBitCell] at h0 h1 ⊢
      nlinarith only [h0, h1, hft0, htp]
    · exact (htable (true, true)) ▸ h11
  exact ⟨i, hi, j, hjF, hij, t, δ, hpi, rfl, htc, htp, hδ, htable, hcell⟩

end Frankl
