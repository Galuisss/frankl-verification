import Frankl.RankPlane
import Frankl.CertificatePacked

/-! Rational corner certificates for the coefficients of a rank supporting plane. -/

namespace Frankl.Certificate

noncomputable def ParameterIntegers.toPlane (p : ParameterIntegers) : Plane :=
  ⟨(p.mean : ℝ)/10^6, (p.entropy : ℝ)/10^6, (p.left : ℝ)/10^6,
    (p.right : ℝ)/10^6, (p.table : ℝ)/10^6, (p.arc : ℝ)/10^6,
    (p.u : ℝ)/10^6, (p.v : ℝ)/10^6⟩

theorem ParameterIntegers.feasible {p : ParameterIntegers} (hp : p.Valid) :
    p.toPlane.Feasible (3917801/10^6) := by
  rcases hp with ⟨hM,hk,hl,hn,hρ,hη,halloc,hu0,hu1,hv0,hv1⟩
  have hk' : (0 : ℝ) ≤ p.entropy := by exact_mod_cast hk
  have hl' : (0 : ℝ) ≤ p.left := by exact_mod_cast hl
  have hn' : (0 : ℝ) ≤ p.right := by exact_mod_cast hn
  have hρ' : (0 : ℝ) ≤ p.table := by exact_mod_cast hρ
  have hη' : (0 : ℝ) ≤ p.arc := by exact_mod_cast hη
  have halloc' : (p.table : ℝ)+p.arc ≤ 3917801 := by exact_mod_cast halloc
  dsimp [toPlane, Plane.Feasible]
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  · linarith

theorem ParameterIntegers.mean_cap {p : ParameterIntegers} (hp : p.Valid) :
    p.toPlane.M ≤ 2*(17/100)*(273024/10^5+3917801/10^6) := by
  have hM : (p.mean : ℝ) ≤ 2260333 := by exact_mod_cast hp.1
  dsimp [toPlane]
  linarith

/-- A real affine form is bounded below by any lower bound valid at all four corners. -/
theorem affine_lower_of_corners {A B C bound m Q ml mh ql qh : ℝ}
    (hm : ml ≤ m ∧ m ≤ mh) (hQ : ql ≤ Q ∧ Q ≤ qh)
    (h00 : bound ≤ C+A*ml+B*ql) (h01 : bound ≤ C+A*ml+B*qh)
    (h10 : bound ≤ C+A*mh+B*ql) (h11 : bound ≤ C+A*mh+B*qh) :
    bound ≤ C+A*m+B*Q := by
  by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr hm.1),
      mul_nonneg hB (sub_nonneg.mpr hQ.1)]
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr hm.1),
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge hB)) (sub_nonneg.mpr hQ.2)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hA)) (sub_nonneg.mpr hm.2),
      mul_nonneg hB (sub_nonneg.mpr hQ.1)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hA)) (sub_nonneg.mpr hm.2),
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge hB)) (sub_nonneg.mpr hQ.2)]

noncomputable def coefficientSlopeM (P : Plane) (lam : ℝ) : Fin 11 → ℝ :=
  ![-P.M,0,2*lam,0,0,0,0,0,0,0,0]

noncomputable def coefficientSlopeQ (P : Plane) (lam mu a b : ℝ) : Fin 11 → ℝ :=
  ![(lam+P.ρ)*a*b-P.ρ*P.u^2,0,0,-(lam+P.ρ)*(a+b),0,0,0,
    2*(mu-P.ρ-P.η)*a,-(mu-P.ρ-P.η),2*P.ρ*P.u,0]

theorem coefficient_affine (P : Plane) (m Q eps z lam mu w a b : ℝ) (i : Fin 11) :
    P.coeff m (m-eps) Q z lam mu w a b i =
      P.coeff 0 (-eps) 0 z lam mu w a b i +
        coefficientSlopeM P lam i*m + coefficientSlopeQ P lam mu a b i*Q := by
  fin_cases i <;> simp [Plane.coeff, coefficientSlopeM, coefficientSlopeQ] <;> ring

/-- Four rational corner comparisons control a coefficient throughout the constant rectangle. -/
theorem coefficient_lower_of_corners (P : Plane)
    {m Q ml mh ql qh eps z lam mu w a b : ℝ} (c : Fin 11 → ℝ)
    (hm : ml ≤ m ∧ m ≤ mh) (hQ : ql ≤ Q ∧ Q ≤ qh)
    (h00 : ∀ i, c i ≤ P.coeff ml (ml-eps) ql z lam mu w a b i)
    (h01 : ∀ i, c i ≤ P.coeff ml (ml-eps) qh z lam mu w a b i)
    (h10 : ∀ i, c i ≤ P.coeff mh (mh-eps) ql z lam mu w a b i)
    (h11 : ∀ i, c i ≤ P.coeff mh (mh-eps) qh z lam mu w a b i) :
    ∀ i, c i ≤ P.coeff m (m-eps) Q z lam mu w a b i := by
  intro i
  simp only [coefficient_affine] at h00 h01 h10 h11 ⊢
  exact affine_lower_of_corners hm hQ (h00 i) (h01 i) (h10 i) (h11 i)

end Frankl.Certificate

namespace Frankl.Certificate

noncomputable def coefficientMLower : ℝ := 61711474003320219/10^17
noncomputable def coefficientMUpper : ℝ := 61711474003320222/10^17
noncomputable def coefficientQLower : ℝ := 16235550371205011/10^17
noncomputable def coefficientQUpper : ℝ := 16235550371205014/10^17

end Frankl.Certificate

namespace Frankl.Certificate

/-- The signs of the two slopes select a minimizing corner of a rectangle. -/
theorem affine_lower_at_corner {A B C bound m Q ml mh ql qh : ℝ}
    (hm : ml ≤ m ∧ m ≤ mh) (hQ : ql ≤ Q ∧ Q ≤ qh)
    (hc : bound ≤ C+A*(if 0 ≤ A then ml else mh)+B*(if 0 ≤ B then ql else qh)) :
    bound ≤ C+A*m+B*Q := by
  by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B <;> simp only [hA,hB,ite_true,ite_false] at hc
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr hm.1),
      mul_nonneg hB (sub_nonneg.mpr hQ.1)]
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr hm.1),
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge hB)) (sub_nonneg.mpr hQ.2)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hA)) (sub_nonneg.mpr hm.2),
      mul_nonneg hB (sub_nonneg.mpr hQ.1)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hA)) (sub_nonneg.mpr hm.2),
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge hB)) (sub_nonneg.mpr hQ.2)]

/-- A single selected rational corner is sufficient for each coefficient. -/
theorem coefficient_lower_at_corner (P : Plane)
    {m Q ml mh ql qh eps z lam mu w a b : ℝ} (c : Fin 11 → ℝ)
    (hm : ml ≤ m ∧ m ≤ mh) (hQ : ql ≤ Q ∧ Q ≤ qh)
    (hcorner : ∀ i, let mc := if 0 ≤ coefficientSlopeM P lam i then ml else mh
                   let qc := if 0 ≤ coefficientSlopeQ P lam mu a b i then ql else qh
                   c i ≤ P.coeff mc (mc-eps) qc z lam mu w a b i) :
    ∀ i, c i ≤ P.coeff m (m-eps) Q z lam mu w a b i := by
  intro i
  have h := hcorner i
  dsimp only at h
  rw [coefficient_affine] at h ⊢
  exact affine_lower_at_corner hm hQ h

end Frankl.Certificate

namespace Frankl.Certificate

/-- Common-denominator integer numerators for the manuscript's coefficient formulas. -/
def coefficientNumerators (p : ParameterIntegers) (m Q j a b : ℤ) : Fin 11 → ℤ :=
  let S := m-1636*10^11
  let C := 3917801-p.table-p.arc
  let H := (24-j)*10^6+48*p.arc
  ![-8*48*10^37-p.mean*S*48*10^14+(2730240+p.table)*Q*a*b*48+
      p.entropy*170000*48*10^25+p.left*a*48*10^24-p.right*b*48*10^24-
      Q*p.table*p.u^2*48*10^2-H*p.v^2*10^19,
    p.mean*48*10^31,
    2730240*(2*S-10^17)*48*10^14-2*3917801*1636*48*10^25-p.entropy*48*10^31,
    -(2730240+p.table)*Q*(a+b)*48*10^7-p.left*48*10^31+p.right*48*10^31,
    (2730240+3917801-p.arc)*a*48*10^24,
    j*2*10^37,(24-j)*2*10^37,
    2*C*Q*a*48*10^7,-C*Q*48*10^14,2*Q*p.table*p.u*48*10^8,
    2*H*p.v*10^25]

/-- Exact algebraic relation between the integer checker and the real supporting plane. -/
theorem coefficientNumerators_eq (p : ParameterIntegers) (m Q j a b : ℤ) (i : Fin 11) :
    p.toPlane.coeff ((m : ℝ)/10^17) ((m : ℝ)/10^17-1636/10^6)
      ((Q : ℝ)/10^17) (17/100) (273024/10^5) (3917801/10^6)
      ((j : ℝ)/24) ((a : ℝ)/10^7) ((b : ℝ)/10^7) i =
      (coefficientNumerators p m Q j a b i : ℝ)/(48*10^37) := by
  fin_cases i <;>
    norm_num [Plane.coeff, ParameterIntegers.toPlane, coefficientNumerators] <;>
    push_cast <;> ring

/-- One exact integer inequality certifies a real corner coefficient. -/
theorem coefficient_corner_of_integer_check (p : ParameterIntegers)
    (m Q j a b : ℤ) (c : Fin 11 → ℤ)
    (hcheck : ∀ i, c i*(48*10^29) ≤ coefficientNumerators p m Q j a b i) :
    ∀ i, (c i : ℝ)/10^8 ≤
      p.toPlane.coeff ((m : ℝ)/10^17) ((m : ℝ)/10^17-1636/10^6)
        ((Q : ℝ)/10^17) (17/100) (273024/10^5) (3917801/10^6)
        ((j : ℝ)/24) ((a : ℝ)/10^7) ((b : ℝ)/10^7) i := by
  intro i
  rw [coefficientNumerators_eq]
  have h := (Int.cast_le (R := ℝ)).mpr (hcheck i)
  push_cast at h
  linarith

end Frankl.Certificate

namespace Frankl.Certificate

/-- Pure integer corner checks imply all real coefficient bounds on the certified rectangle. -/
theorem coefficient_bound_of_integer_checks (p : ParameterIntegers)
    (j a b : ℤ) (c : Fin 11 → ℤ) {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper)
    (h00 : ∀ i, c i*(48*10^29) ≤ coefficientNumerators p 61711474003320219 16235550371205011 j a b i)
    (h01 : ∀ i, c i*(48*10^29) ≤ coefficientNumerators p 61711474003320219 16235550371205014 j a b i)
    (h10 : ∀ i, c i*(48*10^29) ≤ coefficientNumerators p 61711474003320222 16235550371205011 j a b i)
    (h11 : ∀ i, c i*(48*10^29) ≤ coefficientNumerators p 61711474003320222 16235550371205014 j a b i) :
    ∀ i, (c i : ℝ)/10^8 ≤
      p.toPlane.coeff m (m-1636/10^6) Q (17/100) (273024/10^5) (3917801/10^6)
        ((j : ℝ)/24) ((a : ℝ)/10^7) ((b : ℝ)/10^7) i := by
  apply coefficient_lower_of_corners p.toPlane (fun i => (c i : ℝ)/10^8) hm hQ
  · exact coefficient_corner_of_integer_check p _ _ j a b c h00
  · exact coefficient_corner_of_integer_check p _ _ j a b c h01
  · exact coefficient_corner_of_integer_check p _ _ j a b c h10
  · exact coefficient_corner_of_integer_check p _ _ j a b c h11

end Frankl.Certificate
