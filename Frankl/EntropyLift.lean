import Frankl.EntropyChernoff

/-! Uniform upward-type lifts for real increasing weights. -/

noncomputable section
namespace Frankl.FiniteLaw

attribute [local instance] Classical.propDecidable

open Finset Filter
open scoped BigOperators Topology

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

def maxType (p : FiniteLaw α) (k : ℕ) : α → Fin (k+1) := (p.exists_likely_type k).choose

theorem maxType_probability (p : FiniteLaw α) (k : ℕ) :
    1/((k+1 : ℝ)^Fintype.card α) ≤ ((p.iid k).map typeCode).mass (p.maxType k) :=
  (p.exists_likely_type k).choose_spec

theorem maxType_probability_pos (p : FiniteLaw α) (k : ℕ) :
    0 < ((p.iid k).map typeCode).mass (p.maxType k) :=
  lt_of_lt_of_le (by positivity) (p.maxType_probability k)

theorem maxUpward_nonempty (p : FiniteLaw α) (k : ℕ) : Nonempty (upwardType (p.maxType k)) := by
  obtain ⟨w,hw⟩ := (p.iid k).exists_preimage_of_map_mass_ne_zero typeCode (p.maxType k)
    (ne_of_gt (p.maxType_probability_pos k))
  exact ⟨⟨w,mem_filter.mpr ⟨mem_univ _,⟨w,hw,le_rfl⟩⟩⟩⟩

def liftLaw (p : FiniteLaw α) (k : ℕ) : FiniteLaw (Fin k → α) :=
  letI := p.maxUpward_nonempty k
  (uniform (upwardType (p.maxType k))).map (fun w => w.1)

theorem liftLaw_mass (p : FiniteLaw α) (k : ℕ) (w : Fin k → α) :
    (p.liftLaw k).mass w =
      if w ∈ upwardType (p.maxType k) then ((upwardType (p.maxType k)).card : ℝ)⁻¹ else 0 := by
  exact uniform_finset_mass _ (p.maxUpward_nonempty k) w

theorem liftLaw_density_le (p : FiniteLaw α) (hp : Monotone p.mass) (k : ℕ) (w : Fin k → α) :
    (p.liftLaw k).mass w ≤ (k+1 : ℝ)^Fintype.card α*(p.iid k).mass w := by
  have hd := p.uniform_upward_density_le hp (p.maxType k) (p.maxType_probability_pos k)
    (p.maxUpward_nonempty k) w
  apply hd.trans
  apply (div_le_iff₀ (p.maxType_probability_pos k)).mpr
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (k+1 : ℝ)^Fintype.card α)).mp
    (p.maxType_probability k)
  have hm := mul_le_mul_of_nonneg_left h ((p.iid k).nonneg w)
  nlinarith

theorem liftLaw_event_le (p : FiniteLaw α) (hp : Monotone p.mass) (k : ℕ)
    (E : (Fin k → α) → Prop) [DecidablePred E] :
    (p.liftLaw k).eventMass E ≤ (k+1 : ℝ)^Fintype.card α*(p.iid k).eventMass E :=
  eventMass_mono _ _ _ (by positivity) (p.liftLaw_density_le hp k) E

theorem typeCode_comp_perm {k : ℕ} (w : Fin k → α) (σ : Equiv.Perm (Fin k)) :
    typeCode (w ∘ σ) = typeCode w := by
  funext a
  apply Fin.ext
  change (univ.filter (fun i => w (σ i) = a)).card = (univ.filter (fun i => w i = a)).card
  apply card_bij (fun i _ => σ i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    refine ⟨σ.symm j,?_,by simp⟩
    simpa using hj

theorem upwardType_comp_perm {k : ℕ} (t : α → Fin (k+1)) (w : Fin k → α)
    (σ : Equiv.Perm (Fin k)) : w ∘ σ ∈ upwardType t ↔ w ∈ upwardType t := by
  constructor
  · intro hw
    obtain ⟨v,hv,hvw⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,⟨v ∘ σ.symm,?_,?_⟩⟩
    · rw [typeCode_comp_perm,hv]
    · intro i
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hvw (σ.symm i)
  · intro hw
    obtain ⟨v,hv,hvw⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,⟨v ∘ σ,?_,?_⟩⟩
    · rw [typeCode_comp_perm,hv]
    · intro i
      exact hvw (σ i)

def wordPermEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) : (Fin k → α) ≃ (Fin k → α) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

theorem liftLaw_perm (p : FiniteLaw α) (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (p.liftLaw k).map (wordPermEquiv σ) = p.liftLaw k := by
  ext w
  rw [map_equiv_mass]
  change (p.liftLaw k).mass (w ∘ σ.symm) = (p.liftLaw k).mass w
  rw [liftLaw_mass,liftLaw_mass]
  simp only [upwardType_comp_perm]

theorem liftLaw_column_mean (p : FiniteLaw α) (bit : α → Bool) (k : ℕ) (i j : Fin k) :
    (p.liftLaw k).mean (fun w => bitValue (bit (w i))) =
      (p.liftLaw k).mean (fun w => bitValue (bit (w j))) := by
  let σ := Equiv.swap i j
  have h := (p.liftLaw k).sum_map (wordPermEquiv σ) (fun w => bitValue (bit (w i)))
  rw [p.liftLaw_perm] at h
  simpa only [mean,wordPermEquiv,Equiv.coe_fn_mk,Function.comp_apply,σ,Equiv.swap_apply_left] using h

def empiricalBit {k : ℕ} (bit : α → Bool) (w : Fin k → α) : ℝ :=
  (∑ i,bitValue (bit (w i)))/(k : ℝ)

theorem empiricalBit_mem {k : ℕ} (bit : α → Bool) (w : Fin k → α) :
    empiricalBit bit w ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => (bitValue_mem _).1)) (by positivity)
  · apply div_le_one_of_le₀ _ (by positivity)
    calc
      _ ≤ ∑ _i : Fin k,(1 : ℝ) := sum_le_sum (fun i _ => (bitValue_mem _).2)
      _ = _ := by simp

theorem liftLaw_empirical_mean (p : FiniteLaw α) (bit : α → Bool) (k : ℕ) (j : Fin k) :
    (p.liftLaw k).mean (empiricalBit bit) =
      (p.liftLaw k).mean (fun w => bitValue (bit (w j))) := by
  have he : (p.liftLaw k).mean (empiricalBit bit) =
      (∑ i : Fin k,(p.liftLaw k).mean (fun w => bitValue (bit (w i))))/(k : ℝ) := by
    unfold mean empiricalBit
    simp only [← mul_div_assoc,← sum_div,mul_sum]
    congr 1
    rw [sum_comm]
  rw [he]
  simp_rw [p.liftLaw_column_mean bit k _ j]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  simp [hk]

theorem liftLaw_bad_mass_eventually_lt (p : FiniteLaw α) (hp : Monotone p.mass)
    (bit : α → Bool) (a : ℝ) (ha : p.mean (fun x => bitValue (bit x)) < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (p.liftLaw k).eventMass (fun w => a ≤ empiricalBit bit w) < ε := by
  classical
  obtain ⟨r,hr₀,hr₁,hbound⟩ := p.exists_bit_chernoff_base bit a ha
  have hsmall := (polynomial_geometric_tendsto hr₀ hr₁ (Fintype.card α)).eventually (gt_mem_nhds hε)
  filter_upwards [hsmall,eventually_gt_atTop (0 : ℕ)] with k hk hkpos
  have hd := p.liftLaw_event_le hp k (fun w => a ≤ empiricalBit bit w)
  have he : (p.iid k).eventMass (fun w => a ≤ empiricalBit bit w) =
      (p.iid k).eventMass (fun w => (k : ℝ)*a ≤ ∑ i,bitValue (bit (w i))) := by
    unfold eventMass
    apply sum_congr rfl
    intro w _
    have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hiff : a ≤ empiricalBit bit w ↔ (k : ℝ)*a ≤ ∑ i,bitValue (bit (w i)) := by
      rw [empiricalBit,le_div_iff₀ hk']
      simp only [mul_comm]
    simp only [hiff]
  rw [he] at hd
  have hb := mul_le_mul_of_nonneg_left (hbound k) (by positivity : (0 : ℝ) ≤ (k+1 : ℝ)^Fintype.card α)
  exact (hd.trans hb).trans_lt hk

theorem mean_empirical_le_bad_mass (p : FiniteLaw α) (k : ℕ) (bit : α → Bool)
    (a : ℝ) (ha : 0 ≤ a) :
    (p.liftLaw k).mean (empiricalBit bit) ≤
      a+(p.liftLaw k).eventMass (fun w => a ≤ empiricalBit bit w) := by
  classical
  have h := (p.liftLaw k).mean_mono (fun w => show empiricalBit bit w ≤
      a+(if a ≤ empiricalBit bit w then 1 else 0) from by
    by_cases hw : a ≤ empiricalBit bit w
    · rw [ite_eq_left hw]
      linarith [(empiricalBit_mem bit w).2]
    · rw [ite_eq_right hw,add_zero]
      exact (lt_of_not_ge hw).le)
  rw [mean_add,mean_const] at h
  have he : (p.liftLaw k).mean (fun w => if a ≤ empiricalBit bit w then 1 else 0) =
      (p.liftLaw k).eventMass (fun w => a ≤ empiricalBit bit w) := by
    unfold mean eventMass
    apply sum_congr rfl
    intro w _
    by_cases hw : a ≤ empiricalBit bit w <;> simp [hw]
  rwa [he] at h

/-- Uniform counting on upward closures approximates every increasing real
weight law closely enough to preserve a strict column-frequency bound. -/
theorem liftLaw_columns_eventually_lt (p : FiniteLaw α) (hp : Monotone p.mass)
    (bit : α → Bool) (θ : ℝ) (hθ : p.mean (fun x => bitValue (bit x)) < θ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : Fin k,
      (p.liftLaw k).mean (fun w => bitValue (bit (w j))) < θ := by
  let s := p.mean (fun x => bitValue (bit x))
  let a := (s+θ)/2
  have hsa : s < a := by dsimp [a]; linarith
  have haθ : a < θ := by dsimp [a]; linarith
  have ha : 0 ≤ a := by have hs := (p.mean_bit_mem bit).1; dsimp [a,s]; linarith
  have hb := p.liftLaw_bad_mass_eventually_lt hp bit a hsa (θ-a) (sub_pos.mpr haθ)
  filter_upwards [hb] with k hk
  intro j
  rw [← p.liftLaw_empirical_mean bit k j]
  have hm := p.mean_empirical_le_bad_mass k bit a ha
  linarith

end Frankl.FiniteLaw
