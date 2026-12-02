import Frankl.RegularAlmost
import Frankl.RegularEstimates

/-! Density of separating regular union-closed frequencies above every family maximum. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Every target below one and above a family's maximum is approximated by a separating
    regular union-closed common frequency. -/
theorem exists_regular_frequency_approximation {F : Family α}
    (hu : UnionClosed F) (hn : HasNonempty F) (b : ℝ)
    (hpb : maxFrequency F ≤ b) (hb : b < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q ∈ regularFrequencyValues, |q - b| < ε := by
  have hp0 := maxFrequency_nonneg F
  have hb0 : 0 ≤ b := hp0.trans hpb
  have hN2 : 2 ≤ F.card := card_ge_two_of_maxFrequency_lt_one hn (hpb.trans_lt hb)
  have hN1 : 1 ≤ F.card := by omega
  have hNr : (1 : ℝ) ≤ F.card := by exact_mod_cast hN1
  have hlogN : 0 ≤ Real.log F.card := Real.log_nonneg hNr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let β := (b + 1) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hβhalf : (1 / 2 : ℝ) ≤ β := by dsimp [β]; linarith
  have hiβ : (F.card : ℝ)⁻¹ ≤ β := by
    have h2 : (2 : ℝ) ≤ F.card := by exact_mod_cast hN2
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2
    have hhalf : (F.card : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by simpa only [one_div] using hdiv
    exact hhalf.trans hβhalf
  let C := 2 * (-Real.log (1 - β)) + F.card
  have hlogβ : Real.log (1 - β) ≤ 0 := by
    have h := Real.log_le_log (by linarith : 0 < 1 - β) (by linarith : 1 - β ≤ 1)
    simpa only [Real.log_one] using h
  have hC : 0 ≤ C := by
    dsimp [C]
    have hcard0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith
  let A₀ := (2 * (support F).card + 1 : ℝ)
  let L₀ := 2 * Real.log F.card + Real.log 2
  let A := (1 + C) * A₀
  let D := (1 + C) * L₀
  let E := (1 + A) * (1 + 4 * (2 + D / Real.log 2) ^ 2 * A)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hA : 0 ≤ A := mul_nonneg (by linarith) hA₀
  have hD : 0 ≤ D := mul_nonneg (by linarith) hL₀
  have hlimit : Filter.Tendsto (fun k : ℕ => E * ((k : ℝ) + 1) ^ 17 * β ^ k)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, mul_assoc] using (tendsto_shifted_polynomial_geometric 17 hβ0 hβ1).const_mul E
  have hbudget := Filter.Tendsto.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2) hlimit
  have hdivlimit : Filter.Tendsto (fun k : ℕ => (F.card : ℝ) / k) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_const_div_pow (F.card : ℝ) 1 (by decide)
  have hthreshold : 0 < min (ε / 2) ((1 - b) / 2) := lt_min (by linarith) (by linarith)
  have hdiv := Filter.Tendsto.eventually_lt_const hthreshold hdivlimit
  have hevent : ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ k ∧ (F.card : ℝ) / k < min (ε / 2) ((1 - b) / 2) ∧
        E * ((k : ℝ) + 1) ^ 17 * β ^ k < ε / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hdiv, hbudget] with k hk hd he
    exact ⟨hk, hd, he⟩
  obtain ⟨k, hk, hdiv, hbudget⟩ := hevent.exists
  let x := (k : ℝ) + 1
  let B := rareMarkerBase F (Nat.log F.card k) k
  let bk := regularTarget F b k
  have hgap := regularTarget_gap hn hpb hN2 k (by omega)
  have hbk0 : 0 ≤ bk := hb0.trans (le_max_left _ _)
  have hbk1 : bk < 1 := regularTarget_lt_one hn hpb hb k
  have hbkβ : bk ≤ β := by
    have hg := hgap.2.trans_lt (hdiv.trans_le (min_le_right _ _))
    dsimp [β]
    linarith
  have huB : UnionClosed B := rareMarkerBase_unionClosed hu _ _
  have hnB : HasNonempty B := rareMarkerBase_hasNonempty F _ _
  have hupper : ∀ i ∈ support B, frequency B i ≤ bk := by
    intro i hi
    exact (rareMarkerBase_frequency_upper hn.nonempty _ _ i hi).trans (le_max_right _ _)
  let markers : Fin (k + 1) → Fin (k + 1) × Option (ℕ × α) := fun j => (j, none)
  have hmarkers : ∀ j, 1 - frequency B (markers j) =
      Real.exp (-markerWeight F.card (Nat.log F.card k + j.val)) := by
    intro j
    exact rareMarkerBase_marker_absence hn.nonempty _ _ j
  obtain ⟨d, G, hd, huG, hnG, hspread, hnGcard, hlogG⟩ :=
    exists_nearly_regular_image huB hnB hN1 hk bk hbk1 hupper markers hmarkers
  letI : DecidableEq (support B) := inferInstance
  letI : DecidableEq (EncoderCopies (Fin k) (Fin d)) := inferInstance
  let M := Fintype.card (EncoderCopies (Fin k) (Fin d))
  have hcoeff : 2 * (-Real.log (1 - bk)) + F.card ≤ C := by
    have h := Real.log_le_log (by linarith : 0 < 1 - β) (by linarith : 1 - β ≤ 1 - bk)
    dsimp [C]
    linarith
  have hd' : (d : ℝ) ≤ C * k := hd.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hxk : (k : ℝ) ≤ x := by dsimp [x]; linarith
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hkpow : (k : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
  have hM : (M : ℝ) = 1 + (k : ℝ) * d := by
    dsimp [M]
    simp only [EncoderCopies, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  have hMpoly : (M : ℝ) ≤ (1 + C) * x ^ 2 := by
    rw [hM]
    have hmul := mul_le_mul_of_nonneg_left hd' hk0
    have hpow := mul_le_mul_of_nonneg_left hkpow hC
    nlinarith only [hmul, hpow, hx2]
  obtain ⟨hnBpoly, hlogBpoly⟩ := rareMarkerBase_polynomial_bounds hn.nonempty k
  have hnBpoly : ((support B).card : ℝ) ≤ A₀ * x ^ 2 := hnBpoly
  have hlogBpoly : Real.log (B.card : ℝ) ≤ L₀ * x ^ 2 := hlogBpoly
  have hMN : (M : ℝ) * (support B).card ≤ A * x ^ 4 := by
    calc
      _ ≤ ((1 + C) * x ^ 2) * (A₀ * x ^ 2) :=
        mul_le_mul hMpoly hnBpoly (Nat.cast_nonneg _) (by positivity)
      _ = _ := by dsimp [A]; ring
  have hGnum : ((support G).card : ℝ) ≤ A * x ^ 5 := by
    have hnat : ((support G).card : ℝ) ≤ (M : ℝ) * (support B).card * k := by exact_mod_cast hnGcard
    calc
      _ ≤ _ := hnat
      _ ≤ (A * x ^ 4) * x := mul_le_mul hMN hxk hk0 (by positivity)
      _ = _ := by ring
  have hlogB0 : 0 ≤ Real.log (B.card : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast hnB.nonempty.card_pos)
  have hGlog : Real.log (G.card : ℝ) ≤ D * x ^ 4 := by
    calc
      _ ≤ (M : ℝ) * Real.log B.card := hlogG
      _ ≤ ((1 + C) * x ^ 2) * (L₀ * x ^ 2) := mul_le_mul hMpoly hlogBpoly hlogB0 (by positivity)
      _ = _ := by dsimp [D]; ring
  let δ := (F.card : ℝ)⁻¹ ^ (Nat.log F.card k + k) + (M : ℝ) * (support B).card * bk ^ k
  have hδ : δ ≤ (1 + A) * x ^ 4 * β ^ k := by
    have hη := marker_precision_le_rate hN1 k hiβ
    have hpow : bk ^ k ≤ β ^ k := by gcongr
    have hmask : (M : ℝ) * (support B).card * bk ^ k ≤ (A * x ^ 4) * β ^ k :=
      mul_le_mul hMN hpow (pow_nonneg hbk0 _) (by positivity)
    have hfirst : δ ≤ β ^ k + (A * x ^ 4) * β ^ k := add_le_add hη hmask
    have hfactor : 1 + A * x ^ 4 ≤ (1 + A) * x ^ 4 := by nlinarith only [hx4]
    calc
      δ ≤ _ := hfirst
      _ = (1 + A * x ^ 4) * β ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hβ0.le _)
  have hcost := correction_cost_le hnG.nonempty.card_pos hA hD hx (pow_nonneg hβ0.le k) hGnum hGlog hδ
  have hsmall : δ * (1 + 4 * ((2 + Nat.log 2 G.card : ℕ) : ℝ) ^ 2 * (support G).card) < ε / 2 := by
    have hcost' : δ * (1 + 4 * (2 + (Nat.log 2 G.card : ℝ)) ^ 2 * (support G).card) ≤
        E * x ^ 17 * β ^ k := hcost
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hcost'.trans_lt hbudget
  obtain ⟨q, hq, hnear⟩ := regular_frequency_of_small_spread huG hnG bk δ (ε / 2) hspread hsmall
  have hgapabs : |bk - b| < ε / 2 := by
    rw [abs_of_nonneg hgap.1]
    exact hgap.2.trans_lt (hdiv.trans_le (min_le_left _ _))
  refine ⟨q, hq, ?_⟩
  have htriangle := abs_sub_le q bk b
  linarith

/-- Pointwise form of the regularization theorem, including the endpoint one. -/
theorem regular_frequency_mem_closure {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (b : ℝ) (hpb : maxFrequency F ≤ b) (hb : b ≤ 1) : b ∈ closure regularFrequencyValues := by
  rcases lt_or_eq_of_le hb with hb | rfl
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q, hq, hnear⟩ := exists_regular_frequency_approximation hu hn b hpb hb ε hε
    exact ⟨q, hq, by simpa only [Real.dist_eq, abs_sub_comm] using hnear⟩
  · exact subset_closure one_mem_regularFrequencyValues

/-- The closure of common frequencies of finite separating regular union-closed families
    with a nonempty member is exactly the interval from the optimal universal bound to one. -/
theorem closure_regularFrequencyValues_eq : closure regularFrequencyValues = Set.Icc cUC 1 := by
  apply Set.Subset.antisymm closure_regularFrequencyValues_subset
  have hIoc : Set.Ioc cUC 1 ⊆ closure regularFrequencyValues := by
    intro b hb
    obtain ⟨n, F, hu, hn, hp⟩ := exists_maxFrequency_lt hb.1
    exact regular_frequency_mem_closure hu hn b hp.le hb.2
  have hclosed := closure_minimal hIoc isClosed_closure
  have hne : cUC ≠ 1 := by have h := cUC_le_half; linarith
  rwa [closure_Ioc hne] at hclosed

/-- The approximation can be realized by a sequence of actual finite-ordinal families. -/
theorem exists_regular_family_sequence {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (b : ℝ) (hpb : maxFrequency F ≤ b) (hb : b ≤ 1) :
    ∃ n : ℕ → ℕ, ∃ G : (k : ℕ) → Family (Fin (n k)), ∃ c : ℕ → ℝ,
      (∀ k, UnionClosed (G k) ∧ HasNonempty (G k) ∧ Regular (G k) ∧
        Separating (G k) ∧ HasFrequency (G k) (c k)) ∧
      Filter.Tendsto c Filter.atTop (nhds b) := by
  obtain ⟨c, hc, hlim⟩ := mem_closure_iff_seq_limit.mp (regular_frequency_mem_closure hu hn b hpb hb)
  have hex : ∀ k : ℕ, ∃ n : ℕ, ∃ G : Family (Fin n), UnionClosed G ∧ HasNonempty G ∧
      Regular G ∧ Separating G ∧ HasFrequency G (c k) := hc
  choose n G huG hnG hrG hsG hfG using hex
  exact ⟨n, G, c, fun k => ⟨huG k, hnG k, hrG k, hsG k, hfG k⟩, hlim⟩

end Frankl
