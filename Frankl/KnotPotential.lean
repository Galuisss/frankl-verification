import Frankl.TwoObservations
import Frankl.ContactConstants
import Frankl.TableResponse
import Frankl.CertificatePotentialData

namespace Frankl
open FiniteLaw Certificate
noncomputable section

/-- Any two bracketing segments give the same interpolated value, provided the
formulas on successive segments take the prescribed endpoint values. -/
theorem segment_agreement {n : ℕ} (a F : ℕ → ℝ) (S : ℕ → ℝ → ℝ)
    (hm : StrictMono (fun j : Fin (n+1) => a j.val))
    (h₀ : ∀ j<n, S j 0 = F j) (h₁ : ∀ j<n, S j 1 = F (j+1))
    {j k : ℕ} (hj : j<n) (hk : k<n) {v w : ℝ}
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hx : blend v (a j) (a (j+1)) = blend w (a k) (a (k+1))) : S j v = S k w := by
  have strict' {i l : ℕ} (hil : i<l) (hl : l≤n) : a i < a l :=
    hm (show (⟨i,by omega⟩ : Fin (n+1)) < ⟨l,by omega⟩ from hil)
  have widths (j) (hj : j<n) : a j < a (j+1) := strict' (by omega) (by omega)
  have apart {j k} (hj : j<n) (hk : k<n) (hlt : j<k) {v w : ℝ}
      (hv : v ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
      (h : blend v (a j) (a (j+1)) = blend w (a k) (a (k+1))) : S j v = S k w := by
    unfold blend at h
    have hg : a (j+1) ≤ a k := hm.monotone
      (show (⟨j+1,by omega⟩ : Fin (n+1)) ≤ ⟨k,by omega⟩ from hlt)
    have H₁ := mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr (widths j hj).le)
    have H₂ := mul_nonneg hw.1 (sub_nonneg.mpr (widths k hk).le)
    have heq : j+1=k := by
      by_contra hne
      have := strict' (by omega : j+1<k) hk.le
      nlinarith
    have hv1 : v=1 := by
      by_contra hne
      have := mul_pos (sub_pos.mpr (lt_of_le_of_ne hv.2 hne)) (sub_pos.mpr (widths j hj))
      nlinarith
    have hw0 : w=0 := by
      by_contra hne
      have := mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hne)) (sub_pos.mpr (widths k hk))
      nlinarith
    rw [hv1,hw0,h₁ j hj,h₀ k hk,heq]
  rcases lt_trichotomy j k with hlt|rfl|hgt
  · exact apart hj hk hlt hv hw hx
  · have hz : (v-w)*(a j-a (j+1))=0 := by unfold blend at hx; linarith
    have h := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (widths j hj).ne)
    rw [sub_eq_zero.mp h]
  · exact (apart hk hj hgt hw hv hx.symm).symm

def potentialOn (j : ℕ) (v : ℝ) :=
  earlyValue v (potentialX j) (potentialX (j+1)) (potentialF j) (potentialF (j+1))
    (potentialK j) (potentialK (j+1))

private theorem potential_segment {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j < 38, ∃ v ∈ Set.Icc (0:ℝ) 1, x = blend v (potentialX j) (potentialX (j+1)) := by
  apply exists_blend_nodes _ (by decide)
  · simpa [potential_endpoints.1] using hx.1
  · simpa [potential_endpoints.2] using hx.2

def earlyPotential (x : ℝ) := if hx : x ∈ Set.Icc (0:ℝ) 1 then
  potentialOn (potential_segment hx).choose (potential_segment hx).choose_spec.2.choose else 0

def latePotential (x : ℝ) :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 39)).Nonempty) fun j =>
    (potentialX j-baselineMean)*Real.binEntropy x-potentialF j-potentialK j*(x-potentialX j)

theorem early_on_segment {x v : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {j : ℕ} (hj : j<38)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (he : x = blend v (potentialX j) (potentialX (j+1))) :
    earlyPotential x = potentialOn j v := by
  rw [earlyPotential,dite_eq_left hx]
  have H := (potential_segment hx).choose_spec
  exact segment_agreement potentialX potentialF potentialOn potentialX_strictMono
    (fun j _ => by simp [potentialOn, earlyValue]) (fun j _ => by simp [potentialOn,earlyValue])
    H.1 hj H.2.choose_spec.1 hv (H.2.choose_spec.2.symm.trans he)

theorem late_le_nodes (j : Fin 39) (x : ℝ) :
    latePotential x ≤ (potentialX j-baselineMean)*Real.binEntropy x-potentialF j-potentialK j*(x-potentialX j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem nodeX_strictMono : StrictMono (fun i : Fin 59 => nodeX i.val) := by
  have H : StrictMono (fun i : Fin 59 => nodeData[i.val]!.1) := by
    unfold StrictMono; decide +kernel
  intro i j h
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<200)).mpr
  exact_mod_cast H h

theorem table_on_segment {x v : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {j : ℕ} (hj : j<58)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (he : x = blend v (nodeX j) (nodeX (j+1))) :
    tableAmplitude x = blend v (nodeT j) (nodeT (j+1)) := by
  obtain ⟨k,hk,w,hw,hy,ht⟩ := tableAmplitude_segment hx
  rw [ht]
  exact segment_agreement nodeX nodeT (fun i u => blend u (nodeT i) (nodeT (i+1))) nodeX_strictMono
    (fun _ _ => by simp [blend]) (fun _ _ => by simp [blend]) hk hj hw hv (hy.symm.trans he)

theorem knot_parameter {a b x : ℝ} (hab : a<b) (hx : x ∈ Set.Icc a b) :
    (x-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 ∧ x = blend ((x-a)/(b-a)) a b := by
  have hpos := sub_pos.mpr hab
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
    (div_le_one hpos).mpr (by linarith [hx.2])⟩,?_⟩
  unfold blend; field_simp; ring

def earlySlope (x : ℝ) := if hx : x ∈ Set.Icc (0:ℝ) 1 then
  let j := (potential_segment hx).choose
  let v := (potential_segment hx).choose_spec.2.choose
  (1-v)*potentialK j+v*potentialK (j+1)
  else 0

theorem potential_certificate {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    earlyPotential a+latePotential x+earlySlope a*(x-a) ≤ (a-baselineMean)*Real.binEntropy x := by
  let j := (potential_segment ha).choose
  let v := (potential_segment ha).choose_spec.2.choose
  have hj : j<38 := (potential_segment ha).choose_spec.1
  have hv : v ∈ Set.Icc (0:ℝ) 1 := (potential_segment ha).choose_spec.2.choose_spec.1
  have he : a=blend v (potentialX j) (potentialX (j+1)) := (potential_segment ha).choose_spec.2.choose_spec.2
  have node (i : ℕ) (hi : i<39) : potentialF i+potentialK i*(x-potentialX i)+latePotential x ≤
      (potentialX i-baselineMean)*Real.binEntropy x := by
    have H := late_le_nodes ⟨i,hi⟩ x
    dsimp only at H; linarith
  have H := interpolate_potentials hv (node j (by omega)) (node (j+1) (by omega))
  rw [earlyPotential,earlySlope,dite_eq_left ha,dite_eq_left ha]
  change potentialOn j v+latePotential x+((1-v)*potentialK j+v*potentialK (j+1))*(x-a) ≤ _
  rw [he]
  exact H

end
end Frankl
