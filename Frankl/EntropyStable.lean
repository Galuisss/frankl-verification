import Frankl.EntropySwap

/-! Classification of finite laws stable under all union couplings. -/

noncomputable section
namespace Frankl.FiniteLaw

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_improving_transfer (p : FiniteLaw α) (a b : α) (d : ℝ)
    (hd : 0 < d) (hgap : d < p.mass a-p.mass b) :
    ∃ q : FiniteLaw α,
      (∀ c, q.mass c = p.mass c+d*((if c = b then 1 else 0)-(if c = a then 1 else 0))) ∧
      p.entropy < q.entropy := by
  have hpos : 0 < p.mass a-p.mass b := hd.trans hgap
  have hne : p.mass a ≠ p.mass b := by linarith
  have hab : a ≠ b := by intro he; exact hne (congrArg p.mass he)
  let t := d/(p.mass a-p.mass b)
  have ht₀ : 0 < t := div_pos hd hpos
  have ht₁ : t < 1 := (div_lt_one hpos).mpr hgap
  let q := p.blend (p.map (Equiv.swap a b)) t ht₀.le ht₁.le
  refine ⟨q,?_,p.entropy_blend_swap_gt a b hne t ht₀ ht₁⟩
  intro c
  change (1-t)*p.mass c+t*(p.map (Equiv.swap a b)).mass c = _
  rw [map_equiv_mass]
  simp only [Equiv.symm_swap]
  by_cases ha : c = a
  · subst c
    simp only [Equiv.swap_apply_left,ite_true,ite_eq_right hab]
    dsimp [t]
    field_simp
    ring
  · by_cases hb : c = b
    · subst c
      simp only [Equiv.swap_apply_right,ite_true,ite_eq_right hab.symm]
      dsimp [t]
      field_simp
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      simp only [ite_eq_right ha,ite_eq_right hb]
      ring

variable [SemilatticeSup α]

theorem improves_of_decreasing_weights (p : FiniteLaw α) (a b : α)
    (hab : a ≤ b) (hb : 0 < p.mass b) (hweights : p.mass b < p.mass a) :
    ∃ c : Coupling p p, p.entropy < (c.law.map (fun z => z.1 ⊔ z.2)).entropy := by
  let d := min (p.mass b/2) ((p.mass a-p.mass b)/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd₁ : d ≤ p.mass b/2 := min_le_left _ _
  have hd₂ : d ≤ (p.mass a-p.mass b)/2 := min_le_right _ _
  have hda : d ≤ p.mass a := by linarith
  have hdb : d ≤ p.mass b := by linarith
  have hgap : d < p.mass a-p.mass b := by linarith
  have hne : a ≠ b := by intro he; subst b; exact lt_irrefl _ hweights
  obtain ⟨q,hq,hentropy⟩ := p.exists_improving_transfer a b d hd hgap
  let c := p.swapCoupling a b hne d hd.le hda hdb
  refine ⟨c,?_⟩
  have he : c.law.map (fun z => z.1 ⊔ z.2) = q := by
    ext x
    change ((p.swapLaw a b hne d hd.le hda hdb).map (fun z => z.1 ⊔ z.2)).mass x = _
    rw [swapLaw_union_mass,hq,sup_of_le_right hab]
    simp only [eq_comm]
    ring
  rw [he]
  exact hentropy

theorem improves_of_missing_union (p : FiniteLaw α) (a b : α)
    (ha : 0 < p.mass a) (hb : 0 < p.mass b) (hunion : p.mass (a ⊔ b) = 0) :
    ∃ c : Coupling p p, p.entropy < (c.law.map (fun z => z.1 ⊔ z.2)).entropy := by
  let u := a ⊔ b
  have hab : a ≠ b := by intro he; subst b; simp only [sup_idem] at hunion; linarith
  have hau : a ≠ u := by intro he; have hm := congrArg p.mass he; dsimp [u] at hm; linarith
  have hbu : b ≠ u := by intro he; have hm := congrArg p.mass he; dsimp [u] at hm; linarith
  let d := min (p.mass a) (p.mass b)/4
  have hd : 0 < d := div_pos (lt_min ha hb) (by norm_num)
  have hda : 4*d ≤ p.mass a := by dsimp [d]; linarith [min_le_left (p.mass a) (p.mass b)]
  have hdb : 4*d ≤ p.mass b := by dsimp [d]; linarith [min_le_right (p.mass a) (p.mass b)]
  have hgapa : d < p.mass a-p.mass u := by dsimp [u]; rw [hunion]; linarith
  obtain ⟨r,hr,her⟩ := p.exists_improving_transfer a u d hd hgapa
  have hrb : r.mass b = p.mass b := by rw [hr]; simp [hbu,hab.symm]
  have hru : r.mass u = d := by
    rw [hr]
    simp only [ite_true,ite_eq_right hau.symm,sub_zero,mul_one]
    change p.mass (a ⊔ b)+d = d
    rw [hunion,zero_add]
  have hgapb : d < r.mass b-r.mass u := by rw [hrb,hru]; linarith
  obtain ⟨q,hq,heq⟩ := r.exists_improving_transfer b u d hd hgapb
  have hda' : d ≤ p.mass a := by linarith
  have hdb' : d ≤ p.mass b := by linarith
  let c := p.swapCoupling a b hab d hd.le hda' hdb'
  refine ⟨c,?_⟩
  have he : c.law.map (fun z => z.1 ⊔ z.2) = q := by
    ext x
    change ((p.swapLaw a b hab d hd.le hda' hdb').map (fun z => z.1 ⊔ z.2)).mass x = _
    rw [swapLaw_union_mass,hq,hr]
    simp only [u,eq_comm]
    ring
  rw [he]
  exact her.trans heq

theorem stableUnderUnion_iff (p : FiniteLaw α) :
    p.StableUnderUnion ↔
      (∀ a b, p.mass a ≠ 0 → p.mass b ≠ 0 → p.mass (a ⊔ b) ≠ 0) ∧
      (∀ a b, a ≤ b → p.mass a ≠ 0 → p.mass b ≠ 0 → p.mass a ≤ p.mass b) := by
  constructor
  · intro hstable
    constructor
    · intro a b ha hb hu
      have ha' : 0 < p.mass a := lt_of_le_of_ne (p.nonneg a) (Ne.symm ha)
      have hb' : 0 < p.mass b := lt_of_le_of_ne (p.nonneg b) (Ne.symm hb)
      obtain ⟨c,hc⟩ := p.improves_of_missing_union a b ha' hb' hu
      exact (not_lt_of_ge (hstable c)) hc
    · intro a b hab ha hb
      by_contra h
      have hb' : 0 < p.mass b := lt_of_le_of_ne (p.nonneg b) (Ne.symm hb)
      obtain ⟨c,hc⟩ := p.improves_of_decreasing_weights a b hab hb' (lt_of_not_ge h)
      exact (not_lt_of_ge (hstable c)) hc
  · rintro ⟨hclosed,hmono⟩
    exact p.stableUnderUnion_of_increasing hclosed hmono

end Frankl.FiniteLaw
