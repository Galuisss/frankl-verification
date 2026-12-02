import Frankl.FeatureBounds
import Frankl.EntropyPhi
import Frankl.LocalGains
import Frankl.BaselineBound
import Frankl.UnequalMeans
import Frankl.CertificateCatalogue

namespace Frankl
open Real Set Finset FiniteLaw Certificate
noncomputable section

def localFloor {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ) : ℝ :=
  let avg := fun (f : ℝ → ℝ) => p.mean (f ∘ X)
  let t := avg phi
  let P₀ := baselineQ*t^2 - pairMean p (fun i j => deficit (X i) (X j))
  max (max (P₀+baselineQ*(2*t*avg improvement-avg (fun x => improvement x^2)))
    (P₀+baselineQ*((avg tableAmplitude)^2-t^2))) ((avg amplitude)^2)

def rankFunctional {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ) (w : ℝ) :=
  let e := p.mean (binEntropy ∘ X)
  let U := pairMean p (fun i j => binEntropy (X i * X j))
  (273024/10^5)*(U-e) + (3917801/10^6)*localFloor p X
    - 2*(3917801/10^6)*(baselineMean-p.mean X)*e + w*p.mean (earlyPotential ∘ X)
    +(1-w)*p.mean (latePotential ∘ X)+(1-w)/2*(p.mean (amplitude ∘ X))^2

theorem rankFunctional_concave {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ) :
    ConcaveOn ℝ (Icc 0 1) (rankFunctional p X) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul,rankFunctional]
  let c := 273024/10^5*(pairMean p (fun i j => binEntropy (X i*X j))-p.mean (binEntropy ∘ X))
    +(3917801/10^6)*localFloor p X-2*(3917801/10^6)*(baselineMean-p.mean X)*p.mean (binEntropy ∘ X)
  change a*(c+_+_+_)+b*(c+_+_+_) ≤ c+_+_+_
  rw [show b=1-a by linarith]
  exact le_of_eq (by ring)

theorem phi_zero_only {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hφ : phi x=0) : x=0 ∨ x=1 := by
  by_contra! h
  have hu := diagonalInput_interior (x := x) ⟨lt_of_le_of_ne hx.1 (Ne.symm h.1),lt_of_le_of_ne hx.2 h.2⟩
  have H : 0 < phi x := sqrt_pos.mpr (div_pos (binEntropy_pos hu.1 hu.2) (log_pos (by norm_num)))
  linarith

theorem mean_features {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ) :
    (fun j => p.mean (fun i => features (X i) j)) =
    ![1,p.mean X,p.mean (binEntropy ∘ X),p.mean (phi ∘ X),p.mean (residualFeature ∘ X),
      p.mean (earlyPotential ∘ X)+8,p.mean (latePotential ∘ X)+8,p.mean (improvement ∘ X),
      p.mean (fun i => improvement (X i)^2),p.mean (tableAmplitude ∘ X),p.mean (amplitude ∘ X)] := by
  funext j
  fin_cases j <;> simp [features,Function.comp_def]

theorem rank_law_at_node {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (he : 17/100 ≤ p.mean (binEntropy ∘ X))
    (hs : baselineMean-1636/10^6-1/10^9 ≤ p.mean X) (r : Fin 25)
    (hplanes : ∀ c : Fin 173, ∃ P : Plane, P.Feasible (3917801/10^6) ∧
      -120 ≤ P.M ∧ P.M ≤ 2260333/10^6 ∧ ∀ x ∈ Icc (0:ℝ) 1,
        rankLower r ≤ ∑ j, P.coeff baselineMean (baselineMean-1636/10^6) baselineQ (17/100)
          (273024/10^5) (3917801/10^6) ((r:ℝ)/24) (momentEdge c) (momentEdge (c+1)) j * features x j) :
    rankLower r -134/10^9 ≤ rankFunctional p X ((r:ℝ)/24) := by
  let e := p.mean (binEntropy ∘ X)
  let t := p.mean (phi ∘ X)
  let s := p.mean X
  let U := pairMean p fun i j => binEntropy (X i*X j)
  let loss := pairMean p fun i j => deficit (X i) (X j)
  let P₀ := baselineQ*t^2-loss
  have ht : 41/320 ≤ t := by
    have H := p.mean_mono (fun i => entropy_le_phi (hx i))
    simp only [mean_add,mean_smul,mean_const] at H
    change _ ≤ e at he
    change e ≤ 4/5*t+27/400 at H
    linarith
  have ht' : t ≤ 1 := by
    simpa only [t,Function.comp_def,mean_const] using p.mean_mono (g := fun _ => 1) (fun i => (phi_unit (hx i)).2)
  have he' : e ≤ 1 := by
    have H := p.mean_mono (f := binEntropy ∘ X) (g := fun _ => log 2) fun _ => binEntropy_le_log_two
    rw [mean_const] at H; dsimp [e]; linarith [log_two_lt_d9]
  obtain ⟨c,ha,hb⟩ := momentCells_cover ht ht'
  obtain ⟨P,hP,hMl,hMu,HPL⟩ := hplanes c
  let a := momentEdge c
  let b := momentEdge (c+1)
  let w := (r:ℝ)/24
  have hQ : 0 ≤ baselineQ := (by linarith [baseline_constant_bounds.2.2.1])
  have hw : w ≤ 1 := by dsimp [w]; rw [div_le_one (by norm_num)]; exact_mod_cast (show r.val≤24 by omega)
  have hres := residual_lower p X (phi ∘ X) baselineQ hx (fun i => (phi_unit (hx i)).1)
    (fun i => phi_zero_only (hx i))
  change t*p.mean (residualFeature ∘ X) ≤ P₀ at hres
  have hD := p.mean_nonneg (f := residualFeature ∘ X) fun i => (residualFeature_bounds (hx i)).1
  have hcost := deficit_as_cost p X
  change loss=2*s*e-U at hcost
  let Gc := P₀+baselineQ*(2*t*p.mean (improvement ∘ X)-p.mean (fun i => improvement (X i)^2))
  let Gt := P₀+baselineQ*((p.mean (tableAmplitude ∘ X))^2-t^2)
  let Ga := (p.mean (amplitude ∘ X))^2
  have hmax : localFloor p X = max (max Gc Gt) Ga := rfl
  have H := P.lower (m:=baselineMean) (s:=s) (Q:=baselineQ) (z:=17/100)
    (lam:=273024/10^5) (mu:=3917801/10^6) (a:=a) (b:=b) (w:=w) (e:=e) (t:=t)
    (d:=p.mean (residualFeature ∘ X)) (E:=p.mean (earlyPotential ∘ X)) (N:=p.mean (latePotential ∘ X))
    (A:=p.mean (improvement ∘ X)) (A₂:=p.mean (fun i => improvement (X i)^2))
    (T:=p.mean (tableAmplitude ∘ X)) (B:=p.mean (amplitude ∘ X)) (P₀:=P₀) (U:=U) (G:=localFloor p X)
    hP hQ hw (by norm_num) he ha hb (p.mean_nonneg (fun i => improvement_nonneg (hx i)))
    ((mul_le_mul_of_nonneg_right ha hD).trans hres) (by dsimp [P₀]; linarith)
    (by rw [hmax]; exact (le_max_left Gc Gt).trans (le_max_left ..))
    (by rw [hmax]; exact (le_max_right Gc Gt).trans (le_max_left ..))
    (by rw [hmax]; exact le_max_right ..)
  have Hbase := Plane.lower_of_boxes p (fun i => features (X i)) _ _ (fun i => HPL (X i) (hx i))
  have hmf (j) := congrFun (mean_features p X) j
  simp only [hmf] at Hbase
  rw [P.change_reference (s₀:=baselineMean-1636/10^6)] at H
  have hslack := P.uniform_mean_slack hMl hMu he he' hs
  apply le_trans _ H
  linarith only [Hbase,hslack]

end
end Frankl
