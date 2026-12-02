import Frankl.CertificateRanks.Rank11
import Frankl.CertificateCatalogue
import Frankl.CertificateCoefficientData.Rank09

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.Certificate.Rank11

def cell000CoefficientIntegers : Fin 11 → ℤ := ![13428664, -579894701, -11938224970, 10277059360, 85178025, 45833333, 54166666, -1, -1, 40750753, 2572916]

theorem cell000Coefficient_decode (i : Fin 11) :
    signedAt cell000Coeff i = cell000CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell000Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell000Coeff i : ℝ)/10^8 ≤
      cell000Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (1281250/10^7) (1531920/10^7) i := by
  simp only [cell000Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell000Parameters 11
    1281250 1531920 cell000CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell000Certificate : CellCertificate ⟨11, by decide⟩ ⟨0, by decide⟩ where
  parameters := cell000Parameters
  coeff := cell000Coeff
  data := cell000Rows
  rows := 41
  parameters_valid := cell000Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell000Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell000Coefficient_bound hm hQ i


def cell001CoefficientIntegers : Fin 11 → ℤ := ![-792709519, 1126399, -25106870, -21049622, 101842669, 45833333, 54166666, -1, -1, 42345270, 2572916]

theorem cell001Coefficient_decode (i : Fin 11) :
    signedAt cell001Coeff i = cell001CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell001Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell001Coeff i : ℝ)/10^8 ≤
      cell001Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (1531920/10^7) (1782589/10^7) i := by
  simp only [cell001Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell001Parameters 11
    1531920 1782589 cell001CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell001Certificate : CellCertificate ⟨11, by decide⟩ ⟨1, by decide⟩ where
  parameters := cell001Parameters
  coeff := cell001Coeff
  data := cell001Rows
  rows := 29
  parameters_valid := cell001Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell001Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell001Coefficient_bound hm hQ i


def cell002CoefficientIntegers : Fin 11 → ℤ := ![-793378099, 1326699, -25923470, -22826805, 118507247, 45833333, 54166666, -1, -1, 43939659, 2572916]

theorem cell002Coefficient_decode (i : Fin 11) :
    signedAt cell002Coeff i = cell002CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell002Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell002Coeff i : ℝ)/10^8 ≤
      cell002Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (1782589/10^7) (2033259/10^7) i := by
  simp only [cell002Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell002Parameters 11
    1782589 2033259 cell002CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell002Certificate : CellCertificate ⟨11, by decide⟩ ⟨2, by decide⟩ where
  parameters := cell002Parameters
  coeff := cell002Coeff
  data := cell002Rows
  rows := 40
  parameters_valid := cell002Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell002Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell002Coefficient_bound hm hQ i


def cell003CoefficientIntegers : Fin 11 → ℤ := ![-795514494, 4704599, 24901430, -24200814, 70202862, 45833333, 54166666, 6, -17, 2532025, 43326854]

theorem cell003Coefficient_decode (i : Fin 11) :
    signedAt cell003Coeff i = cell003CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell003Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell003Coeff i : ℝ)/10^8 ≤
      cell003Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (2033259/10^7) (2283929/10^7) i := by
  simp only [cell003Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell003Parameters 11
    2033259 2283929 cell003CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell003Certificate : CellCertificate ⟨11, by decide⟩ ⟨3, by decide⟩ where
  parameters := cell003Parameters
  coeff := cell003Coeff
  data := cell003Rows
  rows := 28
  parameters_valid := cell003Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell003Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell003Coefficient_bound hm hQ i


def cell004CoefficientIntegers : Fin 11 → ℤ := ![-795332955, 4882999, 28076730, -24099661, 85039766, 45833333, 54166666, 7365427, -16124467, 0, 39943454]

theorem cell004Coefficient_decode (i : Fin 11) :
    signedAt cell004Coeff i = cell004CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell004Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell004Coeff i : ℝ)/10^8 ≤
      cell004Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (2283929/10^7) (2534598/10^7) i := by
  simp only [cell004Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell004Parameters 11
    2283929 2534598 cell004CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell004Certificate : CellCertificate ⟨11, by decide⟩ ⟨4, by decide⟩ where
  parameters := cell004Parameters
  coeff := cell004Coeff
  data := cell004Rows
  rows := 27
  parameters_valid := cell004Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell004Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell004Coefficient_bound hm hQ i


def cell005CoefficientIntegers : Fin 11 → ℤ := ![-795185112, 4988299, 28566330, -23581343, 117638474, 45833333, 54166666, 15728308, -31027225, 0, 28469591]

theorem cell005Coefficient_decode (i : Fin 11) :
    signedAt cell005Coeff i = cell005CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell005Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell005Coeff i : ℝ)/10^8 ≤
      cell005Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (2534598/10^7) (2785268/10^7) i := by
  simp only [cell005Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell005Parameters 11
    2534598 2785268 cell005CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell005Certificate : CellCertificate ⟨11, by decide⟩ ⟨5, by decide⟩ where
  parameters := cell005Parameters
  coeff := cell005Coeff
  data := cell005Rows
  rows := 26
  parameters_valid := cell005Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell005Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell005Coefficient_bound hm hQ i


def cell006CoefficientIntegers : Fin 11 → ℤ := ![-795157206, 5462599, 30777630, -25803631, 159443864, 45833333, 54166666, 27080691, -48614158, 0, 19706466]

theorem cell006Coefficient_decode (i : Fin 11) :
    signedAt cell006Coeff i = cell006CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell006Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell006Coeff i : ℝ)/10^8 ≤
      cell006Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (2785268/10^7) (3035938/10^7) i := by
  simp only [cell006Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell006Parameters 11
    2785268 3035938 cell006CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell006Certificate : CellCertificate ⟨11, by decide⟩ ⟨6, by decide⟩ where
  parameters := cell006Parameters
  coeff := cell006Coeff
  data := cell006Rows
  rows := 28
  parameters_valid := cell006Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell006Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell006Coefficient_bound hm hQ i


def cell007CoefficientIntegers : Fin 11 → ℤ := ![-795023875, 5873799, 32394830, -26815714, 190940371, 45833333, 54166666, 35085666, -57783899, 0, 10387365]

theorem cell007Coefficient_decode (i : Fin 11) :
    signedAt cell007Coeff i = cell007CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell007Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell007Coeff i : ℝ)/10^8 ≤
      cell007Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (3035938/10^7) (3286607/10^7) i := by
  simp only [cell007Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell007Parameters 11
    3035938 3286607 cell007CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell007Certificate : CellCertificate ⟨11, by decide⟩ ⟨7, by decide⟩ where
  parameters := cell007Parameters
  coeff := cell007Coeff
  data := cell007Rows
  rows := 28
  parameters_valid := cell007Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell007Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell007Coefficient_bound hm hQ i


def cell008CoefficientIntegers : Fin 11 → ℤ := ![-794907377, 5801499, 32266730, -26288696, 218494980, 45833333, 54166666, 41810673, -63607656, 0, 3385416]

theorem cell008Coefficient_decode (i : Fin 11) :
    signedAt cell008Coeff i = cell008CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell008Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell008Coeff i : ℝ)/10^8 ≤
      cell008Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (3286607/10^7) (3537277/10^7) i := by
  simp only [cell008Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell008Parameters 11
    3286607 3537277 cell008CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell008Certificate : CellCertificate ⟨11, by decide⟩ ⟨8, by decide⟩ where
  parameters := cell008Parameters
  coeff := cell008Coeff
  data := cell008Rows
  rows := 26
  parameters_valid := cell008Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell008Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell008Coefficient_bound hm hQ i


def cell009CoefficientIntegers : Fin 11 → ℤ := ![-795211799, 6075599, 34521430, -27351379, 235159625, 45833333, 54166666, 44999579, -63607656, 0, 3385416]

theorem cell009Coefficient_decode (i : Fin 11) :
    signedAt cell009Coeff i = cell009CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell009Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell009Coeff i : ℝ)/10^8 ≤
      cell009Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (3537277/10^7) (3787946/10^7) i := by
  simp only [cell009Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell009Parameters 11
    3537277 3787946 cell009CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell009Certificate : CellCertificate ⟨11, by decide⟩ ⟨9, by decide⟩ where
  parameters := cell009Parameters
  coeff := cell009Coeff
  data := cell009Rows
  rows := 27
  parameters_valid := cell009Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell009Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell009Coefficient_bound hm hQ i


def cell010CoefficientIntegers : Fin 11 → ℤ := ![-795395940, 6145299, 35985130, -28062462, 245066090, 45833333, 54166666, 45994039, -60711055, 0, 4267821]

theorem cell010Coefficient_decode (i : Fin 11) :
    signedAt cell010Coeff i = cell010CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell010Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell010Coeff i : ℝ)/10^8 ≤
      cell010Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (3787946/10^7) (4038616/10^7) i := by
  simp only [cell010Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell010Parameters 11
    3787946 4038616 cell010CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell010Certificate : CellCertificate ⟨11, by decide⟩ ⟨10, by decide⟩ where
  parameters := cell010Parameters
  coeff := cell010Coeff
  data := cell010Rows
  rows := 27
  parameters_valid := cell010Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell010Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell010Coefficient_bound hm hQ i


def cell011CoefficientIntegers : Fin 11 → ℤ := ![-795472241, 6144599, 40150230, -30141849, 264949687, 45833333, 54166666, 50228174, -62184886, 0, 4480829]

theorem cell011Coefficient_decode (i : Fin 11) :
    signedAt cell011Coeff i = cell011CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell011Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell011Coeff i : ℝ)/10^8 ≤
      cell011Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (4038616/10^7) (4289286/10^7) i := by
  simp only [cell011Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell011Parameters 11
    4038616 4289286 cell011CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell011Certificate : CellCertificate ⟨11, by decide⟩ ⟨11, by decide⟩ where
  parameters := cell011Parameters
  coeff := cell011Coeff
  data := cell011Rows
  rows := 26
  parameters_valid := cell011Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell011Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell011Coefficient_bound hm hQ i


def cell012CoefficientIntegers : Fin 11 → ℤ := ![-795514733, 6143999, 43752330, -31817532, 285153491, 45833333, 54166666, 54566285, -63607656, 0, 3385416]

theorem cell012Coefficient_decode (i : Fin 11) :
    signedAt cell012Coeff i = cell012CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell012Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell012Coeff i : ℝ)/10^8 ≤
      cell012Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (4289286/10^7) (4539955/10^7) i := by
  simp only [cell012Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell012Parameters 11
    4289286 4539955 cell012CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell012Certificate : CellCertificate ⟨11, by decide⟩ ⟨12, by decide⟩ where
  parameters := cell012Parameters
  coeff := cell012Coeff
  data := cell012Rows
  rows := 26
  parameters_valid := cell012Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell012Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell012Coefficient_bound hm hQ i


def cell013CoefficientIntegers : Fin 11 → ℤ := ![-795516658, 7652999, 56646730, -41359615, 226134477, 45833333, 54166666, 33179883, -36542084, 0, 31975173]

theorem cell013Coefficient_decode (i : Fin 11) :
    signedAt cell013Coeff i = cell013CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell013Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell013Coeff i : ℝ)/10^8 ≤
      cell013Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (4539955/10^7) (4790625/10^7) i := by
  simp only [cell013Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell013Parameters 11
    4539955 4790625 cell013CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell013Certificate : CellCertificate ⟨11, by decide⟩ ⟨13, by decide⟩ where
  parameters := cell013Parameters
  coeff := cell013Coeff
  data := cell013Rows
  rows := 30
  parameters_valid := cell013Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell013Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell013Coefficient_bound hm hQ i


def cell014CoefficientIntegers : Fin 11 → ℤ := ![-795343529, 8080499, 61775030, -43581902, 255755180, 45833333, 54166666, 40575764, -42349135, 0, 26073536]

theorem cell014Coefficient_decode (i : Fin 11) :
    signedAt cell014Coeff i = cell014CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell014Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell014Coeff i : ℝ)/10^8 ≤
      cell014Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (4790625/10^7) (5041295/10^7) i := by
  simp only [cell014Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell014Parameters 11
    4790625 5041295 cell014CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell014Certificate : CellCertificate ⟨11, by decide⟩ ⟨14, by decide⟩ where
  parameters := cell014Parameters
  coeff := cell014Coeff
  data := cell014Rows
  rows := 28
  parameters_valid := cell014Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell014Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell014Coefficient_bound hm hQ i


def cell015CoefficientIntegers : Fin 11 → ℤ := ![-795237034, 8011099, 61775030, -45752185, 192919520, 45833333, 54166666, 17950046, -17803012, 0, 51019473]

theorem cell015Coefficient_decode (i : Fin 11) :
    signedAt cell015Coeff i = cell015CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell015Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell015Coeff i : ℝ)/10^8 ≤
      cell015Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (5041295/10^7) (5291964/10^7) i := by
  simp only [cell015Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell015Parameters 11
    5041295 5291964 cell015CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell015Certificate : CellCertificate ⟨11, by decide⟩ ⟨15, by decide⟩ where
  parameters := cell015Parameters
  coeff := cell015Coeff
  data := cell015Rows
  rows := 31
  parameters_valid := cell015Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell015Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell015Coefficient_bound hm hQ i


def cell016CoefficientIntegers : Fin 11 → ℤ := ![-795189124, 7633499, 61775030, -45430768, 206451369, 45833333, 54166666, 20121708, -19011570, 0, 49791230]

theorem cell016Coefficient_decode (i : Fin 11) :
    signedAt cell016Coeff i = cell016CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell016Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell016Coeff i : ℝ)/10^8 ≤
      cell016Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (5291964/10^7) (5542634/10^7) i := by
  simp only [cell016Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell016Parameters 11
    5291964 5542634 cell016CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell016Certificate : CellCertificate ⟨11, by decide⟩ ⟨16, by decide⟩ where
  parameters := cell016Parameters
  coeff := cell016Coeff
  data := cell016Rows
  rows := 29
  parameters_valid := cell016Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell016Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell016Coefficient_bound hm hQ i


def cell017CoefficientIntegers : Fin 11 → ℤ := ![-795211117, 7276899, 61775030, -45111055, 221484596, 45833333, 54166666, 22780875, -20550587, 0, 48227145]

theorem cell017Coefficient_decode (i : Fin 11) :
    signedAt cell017Coeff i = cell017CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell017Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell017Coeff i : ℝ)/10^8 ≤
      cell017Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (5542634/10^7) (5793304/10^7) i := by
  simp only [cell017Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell017Parameters 11
    5542634 5793304 cell017CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell017Certificate : CellCertificate ⟨11, by decide⟩ ⟨17, by decide⟩ where
  parameters := cell017Parameters
  coeff := cell017Coeff
  data := cell017Rows
  rows := 29
  parameters_valid := cell017Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell017Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell017Coefficient_bound hm hQ i


def cell018CoefficientIntegers : Fin 11 → ℤ := ![-795313165, 7932599, 61775030, -49822732, 265372717, 45833333, 54166666, 30888382, -26658693, 4541162, 38580206]

theorem cell018Coefficient_decode (i : Fin 11) :
    signedAt cell018Coeff i = cell018CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell018Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell018Coeff i : ℝ)/10^8 ≤
      cell018Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (5793304/10^7) (6043973/10^7) i := by
  simp only [cell018Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell018Parameters 11
    5793304 6043973 cell018CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell018Certificate : CellCertificate ⟨11, by decide⟩ ⟨18, by decide⟩ where
  parameters := cell018Parameters
  coeff := cell018Coeff
  data := cell018Rows
  rows := 31
  parameters_valid := cell018Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell018Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell018Coefficient_bound hm hQ i


def cell019CoefficientIntegers : Fin 11 → ℤ := ![-795431747, 10680499, 61775030, -61246753, 294742019, 45833333, 54166666, 29453319, -24365860, 14328043, 25528091]

theorem cell019Coefficient_decode (i : Fin 11) :
    signedAt cell019Coeff i = cell019CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell019Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell019Coeff i : ℝ)/10^8 ≤
      cell019Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (6043973/10^7) (6294643/10^7) i := by
  simp only [cell019Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell019Parameters 11
    6043973 6294643 cell019CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell019Certificate : CellCertificate ⟨11, by decide⟩ ⟨19, by decide⟩ where
  parameters := cell019Parameters
  coeff := cell019Coeff
  data := cell019Rows
  rows := 35
  parameters_valid := cell019Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell019Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell019Coefficient_bound hm hQ i


def cell020CoefficientIntegers : Fin 11 → ℤ := ![-795582692, 10146999, 61775030, -64677813, 402985877, 45833333, 54166666, 57838960, -45943004, 19029686, 6460366]

theorem cell020Coefficient_decode (i : Fin 11) :
    signedAt cell020Coeff i = cell020CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell020Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell020Coeff i : ℝ)/10^8 ≤
      cell020Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (6294643/10^7) (6545312/10^7) i := by
  simp only [cell020Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell020Parameters 11
    6294643 6545312 cell020CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell020Certificate : CellCertificate ⟨11, by decide⟩ ⟨20, by decide⟩ where
  parameters := cell020Parameters
  coeff := cell020Coeff
  data := cell020Rows
  rows := 36
  parameters_valid := cell020Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell020Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell020Coefficient_bound hm hQ i


def cell021CoefficientIntegers : Fin 11 → ℤ := ![-795819831, 9719399, 61775030, -65538604, 435135025, 45833333, 54166666, 64525144, -49291115, 20287454, 3385416]

theorem cell021Coefficient_decode (i : Fin 11) :
    signedAt cell021Coeff i = cell021CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell021Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell021Coeff i : ℝ)/10^8 ≤
      cell021Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (6545312/10^7) (6795982/10^7) i := by
  simp only [cell021Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell021Parameters 11
    6545312 6795982 cell021CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell021Certificate : CellCertificate ⟨11, by decide⟩ ⟨21, by decide⟩ where
  parameters := cell021Parameters
  coeff := cell021Coeff
  data := cell021Rows
  rows := 37
  parameters_valid := cell021Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell021Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell021Coefficient_bound hm hQ i


def cell022CoefficientIntegers : Fin 11 → ℤ := ![-796131797, 11369799, 61775030, -75466502, 451799669, 45833333, 54166666, 59390412, -43695241, 28716331, 2572916]

theorem cell022Coefficient_decode (i : Fin 11) :
    signedAt cell022Coeff i = cell022CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell022Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell022Coeff i : ℝ)/10^8 ≤
      cell022Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (6795982/10^7) (7046652/10^7) i := by
  simp only [cell022Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell022Parameters 11
    6795982 7046652 cell022CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell022Certificate : CellCertificate ⟨11, by decide⟩ ⟨22, by decide⟩ where
  parameters := cell022Parameters
  coeff := cell022Coeff
  data := cell022Rows
  rows := 41
  parameters_valid := cell022Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell022Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell022Coefficient_bound hm hQ i


def cell023CoefficientIntegers : Fin 11 → ℤ := ![-796491132, 10520599, 61775030, -73577480, 468464314, 45833333, 54166666, 63262710, -44888489, 27464725, 2572916]

theorem cell023Coefficient_decode (i : Fin 11) :
    signedAt cell023Coeff i = cell023CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell023Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell023Coeff i : ℝ)/10^8 ≤
      cell023Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (7046652/10^7) (7297321/10^7) i := by
  simp only [cell023Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell023Parameters 11
    7046652 7297321 cell023CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell023Certificate : CellCertificate ⟨11, by decide⟩ ⟨23, by decide⟩ where
  parameters := cell023Parameters
  coeff := cell023Coeff
  data := cell023Rows
  rows := 43
  parameters_valid := cell023Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell023Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell023Coefficient_bound hm hQ i


def cell024CoefficientIntegers : Fin 11 → ℤ := ![-796978953, 12968499, 61775030, -87945304, 485128891, 45833333, 54166666, 56563675, -38756467, 39761901, 2572916]

theorem cell024Coefficient_decode (i : Fin 11) :
    signedAt cell024Coeff i = cell024CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell024Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell024Coeff i : ℝ)/10^8 ≤
      cell024Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (7297321/10^7) (7547991/10^7) i := by
  simp only [cell024Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell024Parameters 11
    7297321 7547991 cell024CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell024Certificate : CellCertificate ⟨11, by decide⟩ ⟨24, by decide⟩ where
  parameters := cell024Parameters
  coeff := cell024Coeff
  data := cell024Rows
  rows := 47
  parameters_valid := cell024Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell024Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell024Coefficient_bound hm hQ i


def cell025CoefficientIntegers : Fin 11 → ℤ := ![-797405527, 16047299, 61775030, -105129970, 501793536, 45833333, 54166666, 45155304, -29912135, 54496844, 1760416]

theorem cell025Coefficient_decode (i : Fin 11) :
    signedAt cell025Coeff i = cell025CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell025Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell025Coeff i : ℝ)/10^8 ≤
      cell025Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (7547991/10^7) (7798661/10^7) i := by
  simp only [cell025Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell025Parameters 11
    7547991 7798661 cell025CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell025Certificate : CellCertificate ⟨11, by decide⟩ ⟨25, by decide⟩ where
  parameters := cell025Parameters
  coeff := cell025Coeff
  data := cell025Rows
  rows := 58
  parameters_valid := cell025Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell025Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell025Coefficient_bound hm hQ i


def cell026CoefficientIntegers : Fin 11 → ℤ := ![-797795860, 21139999, 61775030, -132771228, 518458180, 45833333, 54166666, 25006647, -16032655, 78137181, 1760416]

theorem cell026Coefficient_decode (i : Fin 11) :
    signedAt cell026Coeff i = cell026CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell026Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell026Coeff i : ℝ)/10^8 ≤
      cell026Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (7798661/10^7) (8049330/10^7) i := by
  simp only [cell026Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell026Parameters 11
    7798661 8049330 cell026CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell026Certificate : CellCertificate ⟨11, by decide⟩ ⟨26, by decide⟩ where
  parameters := cell026Parameters
  coeff := cell026Coeff
  data := cell026Rows
  rows := 70
  parameters_valid := cell026Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell026Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell026Coefficient_bound hm hQ i


def cell027CoefficientIntegers : Fin 11 → ℤ := ![-798214253, 21056199, 61775030, -134283821, 535122758, 45833333, 54166666, 25437345, -15800909, 79716125, 947916]

theorem cell027Coefficient_decode (i : Fin 11) :
    signedAt cell027Coeff i = cell027CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell027Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell027Coeff i : ℝ)/10^8 ≤
      cell027Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8049330/10^7) (8300000/10^7) i := by
  simp only [cell027Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell027Parameters 11
    8049330 8300000 cell027CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell027Certificate : CellCertificate ⟨11, by decide⟩ ⟨27, by decide⟩ where
  parameters := cell027Parameters
  coeff := cell027Coeff
  data := cell027Rows
  rows := 73
  parameters_valid := cell027Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell027Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell027Coefficient_bound hm hQ i


def cell028CoefficientIntegers : Fin 11 → ℤ := ![-798227389, 20627999, 61775030, -134480899, 551787402, 45833333, 54166666, 26355504, -15876810, 80215504, 947916]

theorem cell028Coefficient_decode (i : Fin 11) :
    signedAt cell028Coeff i = cell028CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell028Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell028Coeff i : ℝ)/10^8 ≤
      cell028Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8300000/10^7) (8311597/10^7) i := by
  simp only [cell028Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell028Parameters 11
    8300000 8311597 cell028CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell028Certificate : CellCertificate ⟨11, by decide⟩ ⟨28, by decide⟩ where
  parameters := cell028Parameters
  coeff := cell028Coeff
  data := cell028Rows
  rows := 75
  parameters_valid := cell028Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell028Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell028Coefficient_bound hm hQ i


def cell029CoefficientIntegers : Fin 11 → ℤ := ![-798248945, 20608199, 61775030, -134490022, 552558376, 45833333, 54166666, 26424202, -15895984, 80238626, 947916]

theorem cell029Coefficient_decode (i : Fin 11) :
    signedAt cell029Coeff i = cell029CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell029Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell029Coeff i : ℝ)/10^8 ≤
      cell029Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8311597/10^7) (8323194/10^7) i := by
  simp only [cell029Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell029Parameters 11
    8311597 8323194 cell029CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell029Certificate : CellCertificate ⟨11, by decide⟩ ⟨29, by decide⟩ where
  parameters := cell029Parameters
  coeff := cell029Coeff
  data := cell029Rows
  rows := 75
  parameters_valid := cell029Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell029Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell029Coefficient_bound hm hQ i


def cell030CoefficientIntegers : Fin 11 → ℤ := ![-798270681, 20588599, 61775030, -134500293, 553329349, 45833333, 54166666, 26491962, -15914542, 80262742, 947916]

theorem cell030Coefficient_decode (i : Fin 11) :
    signedAt cell030Coeff i = cell030CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell030Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell030Coeff i : ℝ)/10^8 ≤
      cell030Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8323194/10^7) (8334792/10^7) i := by
  simp only [cell030Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell030Parameters 11
    8323194 8334792 cell030CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell030Certificate : CellCertificate ⟨11, by decide⟩ ⟨30, by decide⟩ where
  parameters := cell030Parameters
  coeff := cell030Coeff
  data := cell030Rows
  rows := 75
  parameters_valid := cell030Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell030Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell030Coefficient_bound hm hQ i


def cell031CoefficientIntegers : Fin 11 → ℤ := ![-798292689, 20569599, 61775030, -134513207, 554100389, 45833333, 54166666, 26557484, -15931703, 80289166, 947916]

theorem cell031Coefficient_decode (i : Fin 11) :
    signedAt cell031Coeff i = cell031CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell031Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell031Coeff i : ℝ)/10^8 ≤
      cell031Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8334792/10^7) (8346389/10^7) i := by
  simp only [cell031Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell031Parameters 11
    8334792 8346389 cell031CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell031Certificate : CellCertificate ⟨11, by decide⟩ ⟨31, by decide⟩ where
  parameters := cell031Parameters
  coeff := cell031Coeff
  data := cell031Rows
  rows := 75
  parameters_valid := cell031Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell031Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell031Coefficient_bound hm hQ i


def cell032CoefficientIntegers : Fin 11 → ℤ := ![-798314696, 20550499, 61775030, -134526187, 554871362, 45833333, 54166666, 26623028, -15948831, 80315509, 947916]

theorem cell032Coefficient_decode (i : Fin 11) :
    signedAt cell032Coeff i = cell032CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell032Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell032Coeff i : ℝ)/10^8 ≤
      cell032Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8346389/10^7) (8357986/10^7) i := by
  simp only [cell032Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell032Parameters 11
    8346389 8357986 cell032CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell032Certificate : CellCertificate ⟨11, by decide⟩ ⟨32, by decide⟩ where
  parameters := cell032Parameters
  coeff := cell032Coeff
  data := cell032Rows
  rows := 75
  parameters_valid := cell032Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell032Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell032Coefficient_bound hm hQ i


def cell033CoefficientIntegers : Fin 11 → ℤ := ![-798336977, 20531499, 61775030, -134539214, 555642336, 45833333, 54166666, 26688625, -15965943, 80341936, 947916]

theorem cell033Coefficient_decode (i : Fin 11) :
    signedAt cell033Coeff i = cell033CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell033Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell033Coeff i : ℝ)/10^8 ≤
      cell033Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8357986/10^7) (8369583/10^7) i := by
  simp only [cell033Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell033Parameters 11
    8357986 8369583 cell033CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell033Certificate : CellCertificate ⟨11, by decide⟩ ⟨33, by decide⟩ where
  parameters := cell033Parameters
  coeff := cell033Coeff
  data := cell033Rows
  rows := 75
  parameters_valid := cell033Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell033Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell033Coefficient_bound hm hQ i


def cell034CoefficientIntegers : Fin 11 → ℤ := ![-798359491, 20512399, 61775030, -134552098, 556413309, 45833333, 54166666, 26754274, -15983039, 80368350, 947916]

theorem cell034Coefficient_decode (i : Fin 11) :
    signedAt cell034Coeff i = cell034CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell034Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell034Coeff i : ℝ)/10^8 ≤
      cell034Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8369583/10^7) (8381181/10^7) i := by
  simp only [cell034Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell034Parameters 11
    8369583 8381181 cell034CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell034Certificate : CellCertificate ⟨11, by decide⟩ ⟨34, by decide⟩ where
  parameters := cell034Parameters
  coeff := cell034Coeff
  data := cell034Rows
  rows := 76
  parameters_valid := cell034Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell034Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell034Coefficient_bound hm hQ i


def cell035CoefficientIntegers : Fin 11 → ℤ := ![-798382113, 20493399, 61775030, -134565157, 557184349, 45833333, 54166666, 26819950, -16000103, 80394779, 947916]

theorem cell035Coefficient_decode (i : Fin 11) :
    signedAt cell035Coeff i = cell035CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell035Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell035Coeff i : ℝ)/10^8 ≤
      cell035Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8381181/10^7) (8392778/10^7) i := by
  simp only [cell035Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell035Parameters 11
    8381181 8392778 cell035CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell035Certificate : CellCertificate ⟨11, by decide⟩ ⟨35, by decide⟩ where
  parameters := cell035Parameters
  coeff := cell035Coeff
  data := cell035Rows
  rows := 78
  parameters_valid := cell035Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell035Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell035Coefficient_bound hm hQ i


def cell036CoefficientIntegers : Fin 11 → ℤ := ![-798404981, 20474299, 61775030, -134578056, 557955322, 45833333, 54166666, 26885676, -16017150, 80421196, 947916]

theorem cell036Coefficient_decode (i : Fin 11) :
    signedAt cell036Coeff i = cell036CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell036Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell036Coeff i : ℝ)/10^8 ≤
      cell036Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8392778/10^7) (8404375/10^7) i := by
  simp only [cell036Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell036Parameters 11
    8392778 8404375 cell036CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell036Certificate : CellCertificate ⟨11, by decide⟩ ⟨36, by decide⟩ where
  parameters := cell036Parameters
  coeff := cell036Coeff
  data := cell036Rows
  rows := 80
  parameters_valid := cell036Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell036Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell036Coefficient_bound hm hQ i


def cell037CoefficientIntegers : Fin 11 → ℤ := ![-798428042, 20455299, 61775030, -134591029, 558726295, 45833333, 54166666, 26951426, -16034165, 80447629, 947916]

theorem cell037Coefficient_decode (i : Fin 11) :
    signedAt cell037Coeff i = cell037CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell037Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell037Coeff i : ℝ)/10^8 ≤
      cell037Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8404375/10^7) (8415972/10^7) i := by
  simp only [cell037Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell037Parameters 11
    8404375 8415972 cell037CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell037Certificate : CellCertificate ⟨11, by decide⟩ ⟨37, by decide⟩ where
  parameters := cell037Parameters
  coeff := cell037Coeff
  data := cell037Rows
  rows := 81
  parameters_valid := cell037Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell037Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell037Coefficient_bound hm hQ i


def cell038CoefficientIntegers : Fin 11 → ℤ := ![-798451236, 20436299, 61775030, -134604052, 559497269, 45833333, 54166666, 27017228, -16051164, 80474049, 947916]

theorem cell038Coefficient_decode (i : Fin 11) :
    signedAt cell038Coeff i = cell038CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell038Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell038Coeff i : ℝ)/10^8 ≤
      cell038Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8415972/10^7) (8427569/10^7) i := by
  simp only [cell038Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell038Parameters 11
    8415972 8427569 cell038CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell038Certificate : CellCertificate ⟨11, by decide⟩ ⟨38, by decide⟩ where
  parameters := cell038Parameters
  coeff := cell038Coeff
  data := cell038Rows
  rows := 82
  parameters_valid := cell038Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell038Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell038Coefficient_bound hm hQ i


def cell039CoefficientIntegers : Fin 11 → ℤ := ![-798474581, 20417199, 61775030, -134616959, 560268242, 45833333, 54166666, 27083053, -16068130, 80500390, 947916]

theorem cell039Coefficient_decode (i : Fin 11) :
    signedAt cell039Coeff i = cell039CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell039Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell039Coeff i : ℝ)/10^8 ≤
      cell039Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8427569/10^7) (8439167/10^7) i := by
  simp only [cell039Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell039Parameters 11
    8427569 8439167 cell039CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell039Certificate : CellCertificate ⟨11, by decide⟩ ⟨39, by decide⟩ where
  parameters := cell039Parameters
  coeff := cell039Coeff
  data := cell039Rows
  rows := 84
  parameters_valid := cell039Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell039Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell039Coefficient_bound hm hQ i


def cell040CoefficientIntegers : Fin 11 → ℤ := ![-798498198, 20398199, 61775030, -134629915, 561039282, 45833333, 54166666, 27148934, -16085080, 80526815, 947916]

theorem cell040Coefficient_decode (i : Fin 11) :
    signedAt cell040Coeff i = cell040CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell040Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell040Coeff i : ℝ)/10^8 ≤
      cell040Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8439167/10^7) (8450764/10^7) i := by
  simp only [cell040Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell040Parameters 11
    8439167 8450764 cell040CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell040Certificate : CellCertificate ⟨11, by decide⟩ ⟨40, by decide⟩ where
  parameters := cell040Parameters
  coeff := cell040Coeff
  data := cell040Rows
  rows := 86
  parameters_valid := cell040Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell040Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell040Coefficient_bound hm hQ i


def cell041CoefficientIntegers : Fin 11 → ℤ := ![-798521893, 20379099, 61775030, -134642938, 561810255, 45833333, 54166666, 27214834, -16101997, 80553255, 947916]

theorem cell041Coefficient_decode (i : Fin 11) :
    signedAt cell041Coeff i = cell041CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell041Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell041Coeff i : ℝ)/10^8 ≤
      cell041Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8450764/10^7) (8462361/10^7) i := by
  simp only [cell041Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell041Parameters 11
    8450764 8462361 cell041CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell041Certificate : CellCertificate ⟨11, by decide⟩ ⟨41, by decide⟩ where
  parameters := cell041Parameters
  coeff := cell041Coeff
  data := cell041Rows
  rows := 86
  parameters_valid := cell041Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell041Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell041Coefficient_bound hm hQ i


def cell042CoefficientIntegers : Fin 11 → ℤ := ![-798545865, 20360099, 61775030, -134655910, 562581228, 45833333, 54166666, 27280786, -16118898, 80579683, 947916]

theorem cell042Coefficient_decode (i : Fin 11) :
    signedAt cell042Coeff i = cell042CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell042Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell042Coeff i : ℝ)/10^8 ≤
      cell042Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8462361/10^7) (8473958/10^7) i := by
  simp only [cell042Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell042Parameters 11
    8462361 8473958 cell042CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell042Certificate : CellCertificate ⟨11, by decide⟩ ⟨42, by decide⟩ where
  parameters := cell042Parameters
  coeff := cell042Coeff
  data := cell042Rows
  rows := 86
  parameters_valid := cell042Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell042Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell042Coefficient_bound hm hQ i


def cell043CoefficientIntegers : Fin 11 → ℤ := ![-798569985, 20340999, 61775030, -134668841, 563352202, 45833333, 54166666, 27346789, -16135783, 80606100, 947916]

theorem cell043Coefficient_decode (i : Fin 11) :
    signedAt cell043Coeff i = cell043CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell043Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell043Coeff i : ℝ)/10^8 ≤
      cell043Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8473958/10^7) (8485556/10^7) i := by
  simp only [cell043Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell043Parameters 11
    8473958 8485556 cell043CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell043Certificate : CellCertificate ⟨11, by decide⟩ ⟨43, by decide⟩ where
  parameters := cell043Parameters
  coeff := cell043Coeff
  data := cell043Rows
  rows := 87
  parameters_valid := cell043Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell043Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell043Coefficient_bound hm hQ i


def cell044CoefficientIntegers : Fin 11 → ℤ := ![-798594296, 20321999, 61775030, -134681848, 564123241, 45833333, 54166666, 27412818, -16152636, 80632532, 947916]

theorem cell044Coefficient_decode (i : Fin 11) :
    signedAt cell044Coeff i = cell044CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell044Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell044Coeff i : ℝ)/10^8 ≤
      cell044Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8485556/10^7) (8497153/10^7) i := by
  simp only [cell044Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell044Parameters 11
    8485556 8497153 cell044CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell044Certificate : CellCertificate ⟨11, by decide⟩ ⟨44, by decide⟩ where
  parameters := cell044Parameters
  coeff := cell044Coeff
  data := cell044Rows
  rows := 87
  parameters_valid := cell044Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell044Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell044Coefficient_bound hm hQ i


def cell045CoefficientIntegers : Fin 11 → ℤ := ![-798672280, 20302899, 61775030, -134694772, 564894215, 45833333, 54166666, 30666643, -18045246, 80658951, 947916]

theorem cell045Coefficient_decode (i : Fin 11) :
    signedAt cell045Coeff i = cell045CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell045Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell045Coeff i : ℝ)/10^8 ≤
      cell045Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8497153/10^7) (8508750/10^7) i := by
  simp only [cell045Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell045Parameters 11
    8497153 8508750 cell045CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell045Certificate : CellCertificate ⟨11, by decide⟩ ⟨45, by decide⟩ where
  parameters := cell045Parameters
  coeff := cell045Coeff
  data := cell045Rows
  rows := 92
  parameters_valid := cell045Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell045Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell045Coefficient_bound hm hQ i


def cell046CoefficientIntegers : Fin 11 → ℤ := ![-798695019, 20283899, 61775030, -134707753, 565665188, 45833333, 54166666, 30733888, -18060167, 80685281, 947916]

theorem cell046Coefficient_decode (i : Fin 11) :
    signedAt cell046Coeff i = cell046CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell046Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell046Coeff i : ℝ)/10^8 ≤
      cell046Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8508750/10^7) (8520347/10^7) i := by
  simp only [cell046Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell046Parameters 11
    8508750 8520347 cell046CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell046Certificate : CellCertificate ⟨11, by decide⟩ ⟨46, by decide⟩ where
  parameters := cell046Parameters
  coeff := cell046Coeff
  data := cell046Rows
  rows := 93
  parameters_valid := cell046Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell046Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell046Coefficient_bound hm hQ i


def cell047CoefficientIntegers : Fin 11 → ℤ := ![-798717991, 20264799, 61775030, -134720720, 566436161, 45833333, 54166666, 30801147, -18075055, 80711726, 947916]

theorem cell047Coefficient_decode (i : Fin 11) :
    signedAt cell047Coeff i = cell047CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell047Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell047Coeff i : ℝ)/10^8 ≤
      cell047Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8520347/10^7) (8531944/10^7) i := by
  simp only [cell047Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell047Parameters 11
    8520347 8531944 cell047CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell047Certificate : CellCertificate ⟨11, by decide⟩ ⟨47, by decide⟩ where
  parameters := cell047Parameters
  coeff := cell047Coeff
  data := cell047Rows
  rows := 95
  parameters_valid := cell047Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell047Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell047Coefficient_bound hm hQ i


def cell048CoefficientIntegers : Fin 11 → ℤ := ![-798741145, 20245799, 61775030, -134733727, 567207135, 45833333, 54166666, 30868475, -18089943, 80738135, 947916]

theorem cell048Coefficient_decode (i : Fin 11) :
    signedAt cell048Coeff i = cell048CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell048Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell048Coeff i : ℝ)/10^8 ≤
      cell048Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8531944/10^7) (8543542/10^7) i := by
  simp only [cell048Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell048Parameters 11
    8531944 8543542 cell048CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell048Certificate : CellCertificate ⟨11, by decide⟩ ⟨48, by decide⟩ where
  parameters := cell048Parameters
  coeff := cell048Coeff
  data := cell048Rows
  rows := 96
  parameters_valid := cell048Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell048Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell048Coefficient_bound hm hQ i


def cell049CoefficientIntegers : Fin 11 → ℤ := ![-798764510, 20226799, 61775030, -134746721, 567978175, 45833333, 54166666, 30935820, -18104798, 80764568, 947916]

theorem cell049Coefficient_decode (i : Fin 11) :
    signedAt cell049Coeff i = cell049CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell049Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell049Coeff i : ℝ)/10^8 ≤
      cell049Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8543542/10^7) (8555139/10^7) i := by
  simp only [cell049Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell049Parameters 11
    8543542 8555139 cell049CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell049Certificate : CellCertificate ⟨11, by decide⟩ ⟨49, by decide⟩ where
  parameters := cell049Parameters
  coeff := cell049Coeff
  data := cell049Rows
  rows := 96
  parameters_valid := cell049Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell049Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell049Coefficient_bound hm hQ i


def cell050CoefficientIntegers : Fin 11 → ℤ := ![-798788034, 20207699, 61775030, -134759665, 568749148, 45833333, 54166666, 31003203, -18119638, 80790996, 947916]

theorem cell050Coefficient_decode (i : Fin 11) :
    signedAt cell050Coeff i = cell050CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell050Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell050Coeff i : ℝ)/10^8 ≤
      cell050Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8555139/10^7) (8566736/10^7) i := by
  simp only [cell050Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell050Parameters 11
    8555139 8566736 cell050CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell050Certificate : CellCertificate ⟨11, by decide⟩ ⟨50, by decide⟩ where
  parameters := cell050Parameters
  coeff := cell050Coeff
  data := cell050Rows
  rows := 96
  parameters_valid := cell050Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell050Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell050Coefficient_bound hm hQ i


def cell051CoefficientIntegers : Fin 11 → ℤ := ![-798811747, 20188699, 61775030, -134772667, 569520121, 45833333, 54166666, 31070626, -18134461, 80817417, 947916]

theorem cell051Coefficient_decode (i : Fin 11) :
    signedAt cell051Coeff i = cell051CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell051Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell051Coeff i : ℝ)/10^8 ≤
      cell051Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8566736/10^7) (8578333/10^7) i := by
  simp only [cell051Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell051Parameters 11
    8566736 8578333 cell051CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell051Certificate : CellCertificate ⟨11, by decide⟩ ⟨51, by decide⟩ where
  parameters := cell051Parameters
  coeff := cell051Coeff
  data := cell051Rows
  rows := 99
  parameters_valid := cell051Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell051Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell051Coefficient_bound hm hQ i


def cell052CoefficientIntegers : Fin 11 → ℤ := ![-798835604, 20169599, 61775030, -134785638, 570291094, 45833333, 54166666, 31138091, -18149268, 80843834, 947916]

theorem cell052Coefficient_decode (i : Fin 11) :
    signedAt cell052Coeff i = cell052CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell052Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell052Coeff i : ℝ)/10^8 ≤
      cell052Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8578333/10^7) (8589931/10^7) i := by
  simp only [cell052Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell052Parameters 11
    8578333 8589931 cell052CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell052Certificate : CellCertificate ⟨11, by decide⟩ ⟨52, by decide⟩ where
  parameters := cell052Parameters
  coeff := cell052Coeff
  data := cell052Rows
  rows := 99
  parameters_valid := cell052Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell052Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell052Coefficient_bound hm hQ i


def cell053CoefficientIntegers : Fin 11 → ℤ := ![-798859653, 20150599, 61775030, -134798596, 571062134, 45833333, 54166666, 31205572, -18164042, 80870182, 947916]

theorem cell053Coefficient_decode (i : Fin 11) :
    signedAt cell053Coeff i = cell053CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell053Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell053Coeff i : ℝ)/10^8 ≤
      cell053Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8589931/10^7) (8601528/10^7) i := by
  simp only [cell053Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell053Parameters 11
    8589931 8601528 cell053CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell053Certificate : CellCertificate ⟨11, by decide⟩ ⟨53, by decide⟩ where
  parameters := cell053Parameters
  coeff := cell053Coeff
  data := cell053Rows
  rows := 102
  parameters_valid := cell053Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell053Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell053Coefficient_bound hm hQ i


def cell054CoefficientIntegers : Fin 11 → ℤ := ![-798883942, 20131499, 61775030, -134811504, 571833108, 45833333, 54166666, 31273090, -18178800, 80896617, 947916]

theorem cell054Coefficient_decode (i : Fin 11) :
    signedAt cell054Coeff i = cell054CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell054Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell054Coeff i : ℝ)/10^8 ≤
      cell054Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8601528/10^7) (8613125/10^7) i := by
  simp only [cell054Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell054Parameters 11
    8601528 8613125 cell054CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell054Certificate : CellCertificate ⟨11, by decide⟩ ⟨54, by decide⟩ where
  parameters := cell054Parameters
  coeff := cell054Coeff
  data := cell054Rows
  rows := 103
  parameters_valid := cell054Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell054Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell054Coefficient_bound hm hQ i


def cell055CoefficientIntegers : Fin 11 → ℤ := ![-798908332, 20112499, 61775030, -134824544, 572604081, 45833333, 54166666, 31340677, -18193558, 80923017, 947916]

theorem cell055Coefficient_decode (i : Fin 11) :
    signedAt cell055Coeff i = cell055CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell055Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell055Coeff i : ℝ)/10^8 ≤
      cell055Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8613125/10^7) (8624722/10^7) i := by
  simp only [cell055Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell055Parameters 11
    8613125 8624722 cell055CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell055Certificate : CellCertificate ⟨11, by decide⟩ ⟨55, by decide⟩ where
  parameters := cell055Parameters
  coeff := cell055Coeff
  data := cell055Rows
  rows := 104
  parameters_valid := cell055Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell055Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell055Coefficient_bound hm hQ i


def cell056CoefficientIntegers : Fin 11 → ℤ := ![-798932960, 20093399, 61775030, -134837499, 573375054, 45833333, 54166666, 31408248, -18208268, 80949470, 947916]

theorem cell056Coefficient_decode (i : Fin 11) :
    signedAt cell056Coeff i = cell056CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell056Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell056Coeff i : ℝ)/10^8 ≤
      cell056Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8624722/10^7) (8636319/10^7) i := by
  simp only [cell056Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell056Parameters 11
    8624722 8636319 cell056CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell056Certificate : CellCertificate ⟨11, by decide⟩ ⟨56, by decide⟩ where
  parameters := cell056Parameters
  coeff := cell056Coeff
  data := cell056Rows
  rows := 104
  parameters_valid := cell056Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell056Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell056Coefficient_bound hm hQ i


def cell057CoefficientIntegers : Fin 11 → ℤ := ![-798957137, 20360399, 61775030, -135941761, 574146028, 45833333, 54166666, 30609104, -17721152, 81871250, 270833]

theorem cell057Coefficient_decode (i : Fin 11) :
    signedAt cell057Coeff i = cell057CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell057Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell057Coeff i : ℝ)/10^8 ≤
      cell057Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8636319/10^7) (8647917/10^7) i := by
  simp only [cell057Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell057Parameters 11
    8636319 8647917 cell057CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell057Certificate : CellCertificate ⟨11, by decide⟩ ⟨57, by decide⟩ where
  parameters := cell057Parameters
  coeff := cell057Coeff
  data := cell057Rows
  rows := 106
  parameters_valid := cell057Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell057Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell057Coefficient_bound hm hQ i


def cell058CoefficientIntegers : Fin 11 → ℤ := ![-798982533, 22598699, 61775030, -132504145, 465361969, 45833333, 54166666, 28, -17, 76842102, 1537671]

theorem cell058Coefficient_decode (i : Fin 11) :
    signedAt cell058Coeff i = cell058CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell058Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell058Coeff i : ℝ)/10^8 ≤
      cell058Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8647917/10^7) (8659514/10^7) i := by
  simp only [cell058Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell058Parameters 11
    8647917 8659514 cell058CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell058Certificate : CellCertificate ⟨11, by decide⟩ ⟨58, by decide⟩ where
  parameters := cell058Parameters
  coeff := cell058Coeff
  data := cell058Rows
  rows := 106
  parameters_valid := cell058Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell058Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell058Coefficient_bound hm hQ i


def cell059CoefficientIntegers : Fin 11 → ℤ := ![-798992286, 32323199, 61775030, -119789908, 407245166, 45833333, 54166666, 28, -17, 57216581, 2216010]

theorem cell059Coefficient_decode (i : Fin 11) :
    signedAt cell059Coeff i = cell059CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell059Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell059Coeff i : ℝ)/10^8 ≤
      cell059Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8659514/10^7) (8671111/10^7) i := by
  simp only [cell059Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell059Parameters 11
    8659514 8671111 cell059CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell059Certificate : CellCertificate ⟨11, by decide⟩ ⟨59, by decide⟩ where
  parameters := cell059Parameters
  coeff := cell059Coeff
  data := cell059Rows
  rows := 82
  parameters_valid := cell059Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell059Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell059Coefficient_bound hm hQ i


def cell060CoefficientIntegers : Fin 11 → ℤ := ![-799007799, 32322299, 61775030, -119693054, 407391859, 45833333, 54166666, 28, -17, 57120215, 2220608]

theorem cell060Coefficient_decode (i : Fin 11) :
    signedAt cell060Coeff i = cell060CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell060Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell060Coeff i : ℝ)/10^8 ≤
      cell060Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8671111/10^7) (8682708/10^7) i := by
  simp only [cell060Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell060Parameters 11
    8671111 8682708 cell060CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell060Certificate : CellCertificate ⟨11, by decide⟩ ⟨60, by decide⟩ where
  parameters := cell060Parameters
  coeff := cell060Coeff
  data := cell060Rows
  rows := 83
  parameters_valid := cell060Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell060Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell060Coefficient_bound hm hQ i


def cell061CoefficientIntegers : Fin 11 → ℤ := ![-799023582, 32321399, 61775030, -119596301, 407538528, 45833333, 54166666, 28, -17, 57024088, 2225194]

theorem cell061Coefficient_decode (i : Fin 11) :
    signedAt cell061Coeff i = cell061CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell061Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell061Coeff i : ℝ)/10^8 ≤
      cell061Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8682708/10^7) (8694306/10^7) i := by
  simp only [cell061Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell061Parameters 11
    8682708 8694306 cell061CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell061Certificate : CellCertificate ⟨11, by decide⟩ ⟨61, by decide⟩ where
  parameters := cell061Parameters
  coeff := cell061Coeff
  data := cell061Rows
  rows := 84
  parameters_valid := cell061Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell061Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell061Coefficient_bound hm hQ i


def cell062CoefficientIntegers : Fin 11 → ℤ := ![-799039435, 32320399, 61775030, -119499769, 407685311, 45833333, 54166666, 28, -17, 56928167, 2229767]

theorem cell062Coefficient_decode (i : Fin 11) :
    signedAt cell062Coeff i = cell062CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell062Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell062Coeff i : ℝ)/10^8 ≤
      cell062Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8694306/10^7) (8705903/10^7) i := by
  simp only [cell062Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell062Parameters 11
    8694306 8705903 cell062CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell062Certificate : CellCertificate ⟨11, by decide⟩ ⟨62, by decide⟩ where
  parameters := cell062Parameters
  coeff := cell062Coeff
  data := cell062Rows
  rows := 85
  parameters_valid := cell062Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell062Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell062Coefficient_bound hm hQ i


def cell063CoefficientIntegers : Fin 11 → ℤ := ![-799055486, 32319499, 61775030, -119403424, 407832030, 45833333, 54166666, 28, -17, 56832422, 2234328]

theorem cell063Coefficient_decode (i : Fin 11) :
    signedAt cell063Coeff i = cell063CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell063Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell063Coeff i : ℝ)/10^8 ≤
      cell063Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8705903/10^7) (8717500/10^7) i := by
  simp only [cell063Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell063Parameters 11
    8705903 8717500 cell063CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell063Certificate : CellCertificate ⟨11, by decide⟩ ⟨63, by decide⟩ where
  parameters := cell063Parameters
  coeff := cell063Coeff
  data := cell063Rows
  rows := 85
  parameters_valid := cell063Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell063Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell063Coefficient_bound hm hQ i


def cell064CoefficientIntegers : Fin 11 → ℤ := ![-799071692, 32318499, 61775030, -119307204, 407978825, 45833333, 54166666, 28, -17, 56736883, 2238876]

theorem cell064Coefficient_decode (i : Fin 11) :
    signedAt cell064Coeff i = cell064CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell064Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell064Coeff i : ℝ)/10^8 ≤
      cell064Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8717500/10^7) (8729097/10^7) i := by
  simp only [cell064Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell064Parameters 11
    8717500 8729097 cell064CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell064Certificate : CellCertificate ⟨11, by decide⟩ ⟨64, by decide⟩ where
  parameters := cell064Parameters
  coeff := cell064Coeff
  data := cell064Rows
  rows := 86
  parameters_valid := cell064Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell064Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell064Coefficient_bound hm hQ i


def cell065CoefficientIntegers : Fin 11 → ℤ := ![-799088003, 32317599, 61775030, -119211311, 408125700, 45833333, 54166666, 28, -17, 56641552, 2243411]

theorem cell065Coefficient_decode (i : Fin 11) :
    signedAt cell065Coeff i = cell065CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell065Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell065Coeff i : ℝ)/10^8 ≤
      cell065Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8729097/10^7) (8740694/10^7) i := by
  simp only [cell065Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell065Parameters 11
    8729097 8740694 cell065CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell065Certificate : CellCertificate ⟨11, by decide⟩ ⟨65, by decide⟩ where
  parameters := cell065Parameters
  coeff := cell065Coeff
  data := cell065Rows
  rows := 86
  parameters_valid := cell065Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell065Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell065Coefficient_bound hm hQ i


def cell066CoefficientIntegers : Fin 11 → ℤ := ![-799104523, 32316699, 61775030, -119115496, 408272484, 45833333, 54166666, 28, -17, 56546370, 2247935]

theorem cell066Coefficient_decode (i : Fin 11) :
    signedAt cell066Coeff i = cell066CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell066Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell066Coeff i : ℝ)/10^8 ≤
      cell066Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8740694/10^7) (8752292/10^7) i := by
  simp only [cell066Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell066Parameters 11
    8740694 8752292 cell066CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell066Certificate : CellCertificate ⟨11, by decide⟩ ⟨66, by decide⟩ where
  parameters := cell066Parameters
  coeff := cell066Coeff
  data := cell066Rows
  rows := 87
  parameters_valid := cell066Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell066Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell066Coefficient_bound hm hQ i


def cell067CoefficientIntegers : Fin 11 → ℤ := ![-799121108, 32315699, 61775030, -119019910, 408419404, 45833333, 54166666, 28, -17, 56451397, 2252446]

theorem cell067Coefficient_decode (i : Fin 11) :
    signedAt cell067Coeff i = cell067CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell067Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell067Coeff i : ℝ)/10^8 ≤
      cell067Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8752292/10^7) (8763889/10^7) i := by
  simp only [cell067Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell067Parameters 11
    8752292 8763889 cell067CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell067Certificate : CellCertificate ⟨11, by decide⟩ ⟨67, by decide⟩ where
  parameters := cell067Parameters
  coeff := cell067Coeff
  data := cell067Rows
  rows := 88
  parameters_valid := cell067Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell067Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell067Coefficient_bound hm hQ i


def cell068CoefficientIntegers : Fin 11 → ℤ := ![-799137831, 32314799, 61775030, -118924518, 408566282, 45833333, 54166666, 28, -17, 56356542, 2256945]

theorem cell068Coefficient_decode (i : Fin 11) :
    signedAt cell068Coeff i = cell068CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell068Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell068Coeff i : ℝ)/10^8 ≤
      cell068Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8763889/10^7) (8775486/10^7) i := by
  simp only [cell068Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell068Parameters 11
    8763889 8775486 cell068CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell068Certificate : CellCertificate ⟨11, by decide⟩ ⟨68, by decide⟩ where
  parameters := cell068Parameters
  coeff := cell068Coeff
  data := cell068Rows
  rows := 90
  parameters_valid := cell068Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell068Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell068Coefficient_bound hm hQ i


def cell069CoefficientIntegers : Fin 11 → ℤ := ![-799135378, 32502099, 61775030, -62741211, 239591828, 45833333, 54166666, -1, -1, 0, 7783320]

theorem cell069Coefficient_decode (i : Fin 11) :
    signedAt cell069Coeff i = cell069CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell069Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell069Coeff i : ℝ)/10^8 ≤
      cell069Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8775486/10^7) (8787083/10^7) i := by
  simp only [cell069Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell069Parameters 11
    8775486 8787083 cell069CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell069Certificate : CellCertificate ⟨11, by decide⟩ ⟨69, by decide⟩ where
  parameters := cell069Parameters
  coeff := cell069Coeff
  data := cell069Rows
  rows := 127
  parameters_valid := cell069Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell069Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell069Coefficient_bound hm hQ i


def cell070CoefficientIntegers : Fin 11 → ℤ := ![-799153023, 32504999, 61775030, -62744027, 239908454, 45833333, 54166666, -1, -1, 0, 7857878]

theorem cell070Coefficient_decode (i : Fin 11) :
    signedAt cell070Coeff i = cell070CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell070Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell070Coeff i : ℝ)/10^8 ≤
      cell070Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8787083/10^7) (8798681/10^7) i := by
  simp only [cell070Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell070Parameters 11
    8787083 8798681 cell070CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell070Certificate : CellCertificate ⟨11, by decide⟩ ⟨70, by decide⟩ where
  parameters := cell070Parameters
  coeff := cell070Coeff
  data := cell070Rows
  rows := 127
  parameters_valid := cell070Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell070Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell070Coefficient_bound hm hQ i


def cell071CoefficientIntegers : Fin 11 → ℤ := ![-799170716, 32504099, 61775030, -62743443, 240225108, 45833333, 54166666, -1, -1, 0, 7855364]

theorem cell071Coefficient_decode (i : Fin 11) :
    signedAt cell071Coeff i = cell071CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell071Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell071Coeff i : ℝ)/10^8 ≤
      cell071Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8798681/10^7) (8810278/10^7) i := by
  simp only [cell071Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell071Parameters 11
    8798681 8810278 cell071CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell071Certificate : CellCertificate ⟨11, by decide⟩ ⟨71, by decide⟩ where
  parameters := cell071Parameters
  coeff := cell071Coeff
  data := cell071Rows
  rows := 131
  parameters_valid := cell071Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell071Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell071Coefficient_bound hm hQ i


def cell072CoefficientIntegers : Fin 11 → ℤ := ![-799188533, 32503199, 61775030, -62742855, 240541734, 45833333, 54166666, -1, -1, 0, 7852851]

theorem cell072Coefficient_decode (i : Fin 11) :
    signedAt cell072Coeff i = cell072CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell072Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell072Coeff i : ℝ)/10^8 ≤
      cell072Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8810278/10^7) (8821875/10^7) i := by
  simp only [cell072Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell072Parameters 11
    8810278 8821875 cell072CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell072Certificate : CellCertificate ⟨11, by decide⟩ ⟨72, by decide⟩ where
  parameters := cell072Parameters
  coeff := cell072Coeff
  data := cell072Rows
  rows := 135
  parameters_valid := cell072Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell072Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell072Coefficient_bound hm hQ i


def cell073CoefficientIntegers : Fin 11 → ℤ := ![-799206560, 32502299, 61775030, -62742167, 240858359, 45833333, 54166666, -1, -1, 0, 7850338]

theorem cell073Coefficient_decode (i : Fin 11) :
    signedAt cell073Coeff i = cell073CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell073Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell073Coeff i : ℝ)/10^8 ≤
      cell073Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8821875/10^7) (8833472/10^7) i := by
  simp only [cell073Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell073Parameters 11
    8821875 8833472 cell073CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell073Certificate : CellCertificate ⟨11, by decide⟩ ⟨73, by decide⟩ where
  parameters := cell073Parameters
  coeff := cell073Coeff
  data := cell073Rows
  rows := 138
  parameters_valid := cell073Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell073Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell073Coefficient_bound hm hQ i


def cell074CoefficientIntegers : Fin 11 → ℤ := ![-799224680, 32501499, 61775030, -62741579, 241174985, 45833333, 54166666, -1, -1, 0, 7847825]

theorem cell074Coefficient_decode (i : Fin 11) :
    signedAt cell074Coeff i = cell074CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell074Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell074Coeff i : ℝ)/10^8 ≤
      cell074Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8833472/10^7) (8845069/10^7) i := by
  simp only [cell074Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell074Parameters 11
    8833472 8845069 cell074CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell074Certificate : CellCertificate ⟨11, by decide⟩ ⟨74, by decide⟩ where
  parameters := cell074Parameters
  coeff := cell074Coeff
  data := cell074Rows
  rows := 140
  parameters_valid := cell074Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell074Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell074Coefficient_bound hm hQ i


def cell075CoefficientIntegers : Fin 11 → ℤ := ![-799242857, 32500599, 61775030, -62740995, 241491611, 45833333, 54166666, -1, -1, 0, 7845312]

theorem cell075Coefficient_decode (i : Fin 11) :
    signedAt cell075Coeff i = cell075CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell075Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell075Coeff i : ℝ)/10^8 ≤
      cell075Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8845069/10^7) (8856667/10^7) i := by
  simp only [cell075Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell075Parameters 11
    8845069 8856667 cell075CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell075Certificate : CellCertificate ⟨11, by decide⟩ ⟨75, by decide⟩ where
  parameters := cell075Parameters
  coeff := cell075Coeff
  data := cell075Rows
  rows := 142
  parameters_valid := cell075Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell075Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell075Coefficient_bound hm hQ i


def cell076CoefficientIntegers : Fin 11 → ℤ := ![-799261242, 32499699, 61775030, -62740312, 241808265, 45833333, 54166666, -1, -1, 0, 7842798]

theorem cell076Coefficient_decode (i : Fin 11) :
    signedAt cell076Coeff i = cell076CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell076Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell076Coeff i : ℝ)/10^8 ≤
      cell076Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8856667/10^7) (8868264/10^7) i := by
  simp only [cell076Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell076Parameters 11
    8856667 8868264 cell076CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell076Certificate : CellCertificate ⟨11, by decide⟩ ⟨76, by decide⟩ where
  parameters := cell076Parameters
  coeff := cell076Coeff
  data := cell076Rows
  rows := 142
  parameters_valid := cell076Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell076Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell076Coefficient_bound hm hQ i


def cell077CoefficientIntegers : Fin 11 → ℤ := ![-799279663, 32498799, 61775030, -62739724, 242124891, 45833333, 54166666, -1, -1, 0, 7840285]

theorem cell077Coefficient_decode (i : Fin 11) :
    signedAt cell077Coeff i = cell077CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell077Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell077Coeff i : ℝ)/10^8 ≤
      cell077Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8868264/10^7) (8879861/10^7) i := by
  simp only [cell077Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell077Parameters 11
    8868264 8879861 cell077CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell077Certificate : CellCertificate ⟨11, by decide⟩ ⟨77, by decide⟩ where
  parameters := cell077Parameters
  coeff := cell077Coeff
  data := cell077Rows
  rows := 142
  parameters_valid := cell077Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell077Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell077Coefficient_bound hm hQ i


def cell078CoefficientIntegers : Fin 11 → ℤ := ![-799298266, 32497999, 61775030, -62739136, 242441516, 45833333, 54166666, -1, -1, 0, 7837772]

theorem cell078Coefficient_decode (i : Fin 11) :
    signedAt cell078Coeff i = cell078CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell078Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell078Coeff i : ℝ)/10^8 ≤
      cell078Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8879861/10^7) (8891458/10^7) i := by
  simp only [cell078Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell078Parameters 11
    8879861 8891458 cell078CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell078Certificate : CellCertificate ⟨11, by decide⟩ ⟨78, by decide⟩ where
  parameters := cell078Parameters
  coeff := cell078Coeff
  data := cell078Rows
  rows := 147
  parameters_valid := cell078Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell078Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell078Coefficient_bound hm hQ i


def cell079CoefficientIntegers : Fin 11 → ℤ := ![-799316925, 32497099, 61775030, -62738552, 242758142, 45833333, 54166666, -1, -1, 0, 7835259]

theorem cell079Coefficient_decode (i : Fin 11) :
    signedAt cell079Coeff i = cell079CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell079Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell079Coeff i : ℝ)/10^8 ≤
      cell079Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8891458/10^7) (8903056/10^7) i := by
  simp only [cell079Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell079Parameters 11
    8891458 8903056 cell079CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell079Certificate : CellCertificate ⟨11, by decide⟩ ⟨79, by decide⟩ where
  parameters := cell079Parameters
  coeff := cell079Coeff
  data := cell079Rows
  rows := 149
  parameters_valid := cell079Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell079Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell079Coefficient_bound hm hQ i


def cell080CoefficientIntegers : Fin 11 → ℤ := ![-799335704, 32496199, 61775030, -62737968, 243074796, 45833333, 54166666, -1, -1, 0, 7832746]

theorem cell080Coefficient_decode (i : Fin 11) :
    signedAt cell080Coeff i = cell080CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell080Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell080Coeff i : ℝ)/10^8 ≤
      cell080Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8903056/10^7) (8914653/10^7) i := by
  simp only [cell080Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell080Parameters 11
    8903056 8914653 cell080CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell080Certificate : CellCertificate ⟨11, by decide⟩ ⟨80, by decide⟩ where
  parameters := cell080Parameters
  coeff := cell080Coeff
  data := cell080Rows
  rows := 151
  parameters_valid := cell080Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell080Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell080Coefficient_bound hm hQ i


def cell081CoefficientIntegers : Fin 11 → ℤ := ![-799354758, 32495399, 61775030, -62737280, 243391422, 45833333, 54166666, -1, -1, 0, 7830233]

theorem cell081Coefficient_decode (i : Fin 11) :
    signedAt cell081Coeff i = cell081CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell081Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell081Coeff i : ℝ)/10^8 ≤
      cell081Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8914653/10^7) (8926250/10^7) i := by
  simp only [cell081Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell081Parameters 11
    8914653 8926250 cell081CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell081Certificate : CellCertificate ⟨11, by decide⟩ ⟨81, by decide⟩ where
  parameters := cell081Parameters
  coeff := cell081Coeff
  data := cell081Rows
  rows := 154
  parameters_valid := cell081Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell081Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell081Coefficient_bound hm hQ i


def cell082CoefficientIntegers : Fin 11 → ℤ := ![-799373762, 32494599, 61775030, -62736792, 243708047, 45833333, 54166666, -1, -1, 0, 7828557]

theorem cell082Coefficient_decode (i : Fin 11) :
    signedAt cell082Coeff i = cell082CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell082Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell082Coeff i : ℝ)/10^8 ≤
      cell082Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8926250/10^7) (8937847/10^7) i := by
  simp only [cell082Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell082Parameters 11
    8926250 8937847 cell082CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell082Certificate : CellCertificate ⟨11, by decide⟩ ⟨82, by decide⟩ where
  parameters := cell082Parameters
  coeff := cell082Coeff
  data := cell082Rows
  rows := 156
  parameters_valid := cell082Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell082Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell082Coefficient_bound hm hQ i


def cell083CoefficientIntegers : Fin 11 → ℤ := ![-799392906, 32493699, 61775030, -62736204, 244024673, 45833333, 54166666, -1, -1, 0, 7826044]

theorem cell083Coefficient_decode (i : Fin 11) :
    signedAt cell083Coeff i = cell083CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell083Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell083Coeff i : ℝ)/10^8 ≤
      cell083Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8937847/10^7) (8949444/10^7) i := by
  simp only [cell083Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell083Parameters 11
    8937847 8949444 cell083CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell083Certificate : CellCertificate ⟨11, by decide⟩ ⟨83, by decide⟩ where
  parameters := cell083Parameters
  coeff := cell083Coeff
  data := cell083Rows
  rows := 157
  parameters_valid := cell083Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell083Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell083Coefficient_bound hm hQ i


def cell084CoefficientIntegers : Fin 11 → ℤ := ![-799412251, 32492799, 61775030, -62735521, 244341299, 45833333, 54166666, -1, -1, 0, 7822693]

theorem cell084Coefficient_decode (i : Fin 11) :
    signedAt cell084Coeff i = cell084CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell084Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell084Coeff i : ℝ)/10^8 ≤
      cell084Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8949444/10^7) (8961042/10^7) i := by
  simp only [cell084Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell084Parameters 11
    8949444 8961042 cell084CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell084Certificate : CellCertificate ⟨11, by decide⟩ ⟨84, by decide⟩ where
  parameters := cell084Parameters
  coeff := cell084Coeff
  data := cell084Rows
  rows := 158
  parameters_valid := cell084Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell084Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell084Coefficient_bound hm hQ i


def cell085CoefficientIntegers : Fin 11 → ℤ := ![-799431702, 32491999, 61775030, -62734937, 244657953, 45833333, 54166666, -1, -1, 0, 7821018]

theorem cell085Coefficient_decode (i : Fin 11) :
    signedAt cell085Coeff i = cell085CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell085Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell085Coeff i : ℝ)/10^8 ≤
      cell085Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8961042/10^7) (8972639/10^7) i := by
  simp only [cell085Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell085Parameters 11
    8961042 8972639 cell085CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell085Certificate : CellCertificate ⟨11, by decide⟩ ⟨85, by decide⟩ where
  parameters := cell085Parameters
  coeff := cell085Coeff
  data := cell085Rows
  rows := 164
  parameters_valid := cell085Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell085Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell085Coefficient_bound hm hQ i


def cell086CoefficientIntegers : Fin 11 → ℤ := ![-799451229, 32490999, 61775030, -62734249, 244974579, 45833333, 54166666, -1, -1, 0, 7817667]

theorem cell086Coefficient_decode (i : Fin 11) :
    signedAt cell086Coeff i = cell086CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell086Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell086Coeff i : ℝ)/10^8 ≤
      cell086Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8972639/10^7) (8984236/10^7) i := by
  simp only [cell086Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell086Parameters 11
    8972639 8984236 cell086CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell086Certificate : CellCertificate ⟨11, by decide⟩ ⟨86, by decide⟩ where
  parameters := cell086Parameters
  coeff := cell086Coeff
  data := cell086Rows
  rows := 166
  parameters_valid := cell086Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell086Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell086Coefficient_bound hm hQ i


def cell087CoefficientIntegers : Fin 11 → ℤ := ![-799470909, 32490199, 61775030, -62733661, 245291204, 45833333, 54166666, -1, -1, 0, 7814316]

theorem cell087Coefficient_decode (i : Fin 11) :
    signedAt cell087Coeff i = cell087CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell087Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell087Coeff i : ℝ)/10^8 ≤
      cell087Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8984236/10^7) (8995833/10^7) i := by
  simp only [cell087Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell087Parameters 11
    8984236 8995833 cell087CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell087Certificate : CellCertificate ⟨11, by decide⟩ ⟨87, by decide⟩ where
  parameters := cell087Parameters
  coeff := cell087Coeff
  data := cell087Rows
  rows := 170
  parameters_valid := cell087Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell087Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell087Coefficient_bound hm hQ i


def cell088CoefficientIntegers : Fin 11 → ℤ := ![-799490655, 32489299, 61775030, -62733077, 245607830, 45833333, 54166666, -1, -1, 0, 7811803]

theorem cell088Coefficient_decode (i : Fin 11) :
    signedAt cell088Coeff i = cell088CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell088Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell088Coeff i : ℝ)/10^8 ≤
      cell088Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (8995833/10^7) (9007431/10^7) i := by
  simp only [cell088Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell088Parameters 11
    8995833 9007431 cell088CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell088Certificate : CellCertificate ⟨11, by decide⟩ ⟨88, by decide⟩ where
  parameters := cell088Parameters
  coeff := cell088Coeff
  data := cell088Rows
  rows := 173
  parameters_valid := cell088Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell088Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell088Coefficient_bound hm hQ i


def cell089CoefficientIntegers : Fin 11 → ℤ := ![-799510519, 32488399, 61775030, -62732493, 245924484, 45833333, 54166666, -1, -1, 0, 7809289]

theorem cell089Coefficient_decode (i : Fin 11) :
    signedAt cell089Coeff i = cell089CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell089Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell089Coeff i : ℝ)/10^8 ≤
      cell089Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9007431/10^7) (9019028/10^7) i := by
  simp only [cell089Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell089Parameters 11
    9007431 9019028 cell089CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell089Certificate : CellCertificate ⟨11, by decide⟩ ⟨89, by decide⟩ where
  parameters := cell089Parameters
  coeff := cell089Coeff
  data := cell089Rows
  rows := 177
  parameters_valid := cell089Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell089Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell089Coefficient_bound hm hQ i


def cell090CoefficientIntegers : Fin 11 → ℤ := ![-799530598, 32487499, 61775030, -62731805, 246241110, 45833333, 54166666, -1, -1, 0, 7806776]

theorem cell090Coefficient_decode (i : Fin 11) :
    signedAt cell090Coeff i = cell090CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell090Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell090Coeff i : ℝ)/10^8 ≤
      cell090Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9019028/10^7) (9030625/10^7) i := by
  simp only [cell090Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell090Parameters 11
    9019028 9030625 cell090CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell090Certificate : CellCertificate ⟨11, by decide⟩ ⟨90, by decide⟩ where
  parameters := cell090Parameters
  coeff := cell090Coeff
  data := cell090Rows
  rows := 180
  parameters_valid := cell090Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell090Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell090Coefficient_bound hm hQ i


def cell091CoefficientIntegers : Fin 11 → ℤ := ![-799550769, 32486699, 61775030, -62731217, 246557735, 45833333, 54166666, -1, -1, 0, 7804263]

theorem cell091Coefficient_decode (i : Fin 11) :
    signedAt cell091Coeff i = cell091CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell091Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell091Coeff i : ℝ)/10^8 ≤
      cell091Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9030625/10^7) (9042222/10^7) i := by
  simp only [cell091Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell091Parameters 11
    9030625 9042222 cell091CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell091Certificate : CellCertificate ⟨11, by decide⟩ ⟨91, by decide⟩ where
  parameters := cell091Parameters
  coeff := cell091Coeff
  data := cell091Rows
  rows := 186
  parameters_valid := cell091Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell091Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell091Coefficient_bound hm hQ i


def cell092CoefficientIntegers : Fin 11 → ℤ := ![-799589493, 39846299, 61775030, -67815429, 246874361, 45833333, 54166666, -1, -1, 0, 14660220]

theorem cell092Coefficient_decode (i : Fin 11) :
    signedAt cell092Coeff i = cell092CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell092Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell092Coeff i : ℝ)/10^8 ≤
      cell092Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9042222/10^7) (9053819/10^7) i := by
  simp only [cell092Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell092Parameters 11
    9042222 9053819 cell092CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell092Certificate : CellCertificate ⟨11, by decide⟩ ⟨92, by decide⟩ where
  parameters := cell092Parameters
  coeff := cell092Coeff
  data := cell092Rows
  rows := 230
  parameters_valid := cell092Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell092Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell092Coefficient_bound hm hQ i


def cell093CoefficientIntegers : Fin 11 → ℤ := ![-799603847, 40031299, 61775030, -68025350, 247448387, 45833333, 54166666, 29, -17, 84252, 14650269]

theorem cell093Coefficient_decode (i : Fin 11) :
    signedAt cell093Coeff i = cell093CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell093Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell093Coeff i : ℝ)/10^8 ≤
      cell093Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9053819/10^7) (9065417/10^7) i := by
  simp only [cell093Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell093Parameters 11
    9053819 9065417 cell093CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell093Certificate : CellCertificate ⟨11, by decide⟩ ⟨93, by decide⟩ where
  parameters := cell093Parameters
  coeff := cell093Coeff
  data := cell093Rows
  rows := 242
  parameters_valid := cell093Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell093Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell093Coefficient_bound hm hQ i


def cell094CoefficientIntegers : Fin 11 → ℤ := ![-799618330, 40035199, 61775030, -67983974, 247630568, 45833333, 54166666, 29, -17, 40195, 14655474]

theorem cell094Coefficient_decode (i : Fin 11) :
    signedAt cell094Coeff i = cell094CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell094Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell094Coeff i : ℝ)/10^8 ≤
      cell094Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9065417/10^7) (9077014/10^7) i := by
  simp only [cell094Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell094Parameters 11
    9065417 9077014 cell094CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell094Certificate : CellCertificate ⟨11, by decide⟩ ⟨94, by decide⟩ where
  parameters := cell094Parameters
  coeff := cell094Coeff
  data := cell094Rows
  rows := 255
  parameters_valid := cell094Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell094Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell094Coefficient_bound hm hQ i


def cell095CoefficientIntegers : Fin 11 → ℤ := ![-799632938, 40038999, 61775030, -67946374, 247824267, 45833333, 54166666, -1, -1, 0, 14660220]

theorem cell095Coefficient_decode (i : Fin 11) :
    signedAt cell095Coeff i = cell095CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell095Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell095Coeff i : ℝ)/10^8 ≤
      cell095Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9077014/10^7) (9088611/10^7) i := by
  simp only [cell095Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell095Parameters 11
    9077014 9088611 cell095CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell095Certificate : CellCertificate ⟨11, by decide⟩ ⟨95, by decide⟩ where
  parameters := cell095Parameters
  coeff := cell095Coeff
  data := cell095Rows
  rows := 261
  parameters_valid := cell095Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell095Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell095Coefficient_bound hm hQ i


def cell096CoefficientIntegers : Fin 11 → ℤ := ![-799647596, 40041899, 61775030, -67948386, 248140892, 45833333, 54166666, -1, -1, 0, 14660220]

theorem cell096Coefficient_decode (i : Fin 11) :
    signedAt cell096Coeff i = cell096CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell096Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell096Coeff i : ℝ)/10^8 ≤
      cell096Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9088611/10^7) (9100208/10^7) i := by
  simp only [cell096Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell096Parameters 11
    9088611 9100208 cell096CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell096Certificate : CellCertificate ⟨11, by decide⟩ ⟨96, by decide⟩ where
  parameters := cell096Parameters
  coeff := cell096Coeff
  data := cell096Rows
  rows := 268
  parameters_valid := cell096Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell096Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell096Coefficient_bound hm hQ i


def cell097CoefficientIntegers : Fin 11 → ℤ := ![-799662428, 40044899, 61775030, -67950402, 248457518, 45833333, 54166666, -1, -1, 0, 14660220]

theorem cell097Coefficient_decode (i : Fin 11) :
    signedAt cell097Coeff i = cell097CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell097Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell097Coeff i : ℝ)/10^8 ≤
      cell097Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9100208/10^7) (9111806/10^7) i := by
  simp only [cell097Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell097Parameters 11
    9100208 9111806 cell097CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell097Certificate : CellCertificate ⟨11, by decide⟩ ⟨97, by decide⟩ where
  parameters := cell097Parameters
  coeff := cell097Coeff
  data := cell097Rows
  rows := 276
  parameters_valid := cell097Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell097Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell097Coefficient_bound hm hQ i


def cell098CoefficientIntegers : Fin 11 → ℤ := ![-799677311, 40047799, 61775030, -67952419, 248774172, 45833333, 54166666, -1, -1, 0, 14660220]

theorem cell098Coefficient_decode (i : Fin 11) :
    signedAt cell098Coeff i = cell098CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell098Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell098Coeff i : ℝ)/10^8 ≤
      cell098Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9111806/10^7) (9123403/10^7) i := by
  simp only [cell098Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell098Parameters 11
    9111806 9123403 cell098CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell098Certificate : CellCertificate ⟨11, by decide⟩ ⟨98, by decide⟩ where
  parameters := cell098Parameters
  coeff := cell098Coeff
  data := cell098Rows
  rows := 281
  parameters_valid := cell098Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell098Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell098Coefficient_bound hm hQ i


def cell099CoefficientIntegers : Fin 11 → ℤ := ![-799692063, 40515799, 61775030, -68764537, 250614680, 45833333, 54166666, 29, -17, 497025, 14601759]

theorem cell099Coefficient_decode (i : Fin 11) :
    signedAt cell099Coeff i = cell099CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell099Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell099Coeff i : ℝ)/10^8 ≤
      cell099Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9123403/10^7) (9135000/10^7) i := by
  simp only [cell099Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell099Parameters 11
    9123403 9135000 cell099CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell099Certificate : CellCertificate ⟨11, by decide⟩ ⟨99, by decide⟩ where
  parameters := cell099Parameters
  coeff := cell099Coeff
  data := cell099Rows
  rows := 301
  parameters_valid := cell099Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell099Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell099Coefficient_bound hm hQ i


def cell100CoefficientIntegers : Fin 11 → ℤ := ![-799706873, 40519399, 61775030, -68722507, 250795761, 45833333, 54166666, 29, -17, 452525, 14607027]

theorem cell100Coefficient_decode (i : Fin 11) :
    signedAt cell100Coeff i = cell100CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell100Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell100Coeff i : ℝ)/10^8 ≤
      cell100Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9135000/10^7) (9146597/10^7) i := by
  simp only [cell100Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell100Parameters 11
    9135000 9146597 cell100CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell100Certificate : CellCertificate ⟨11, by decide⟩ ⟨100, by decide⟩ where
  parameters := cell100Parameters
  coeff := cell100Coeff
  data := cell100Rows
  rows := 313
  parameters_valid := cell100Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell100Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell100Coefficient_bound hm hQ i


def cell101CoefficientIntegers : Fin 11 → ℤ := ![-799721695, 40522899, 61775030, -68680524, 250976676, 45833333, 54166666, 29, -17, 408028, 14612287]

theorem cell101Coefficient_decode (i : Fin 11) :
    signedAt cell101Coeff i = cell101CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell101Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell101Coeff i : ℝ)/10^8 ≤
      cell101Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9146597/10^7) (9158194/10^7) i := by
  simp only [cell101Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell101Parameters 11
    9146597 9158194 cell101CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell101Certificate : CellCertificate ⟨11, by decide⟩ ⟨101, by decide⟩ where
  parameters := cell101Parameters
  coeff := cell101Coeff
  data := cell101Rows
  rows := 331
  parameters_valid := cell101Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell101Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell101Coefficient_bound hm hQ i


def cell102CoefficientIntegers : Fin 11 → ℤ := ![-799736741, 40526499, 61775030, -68638521, 251157517, 45833333, 54166666, 29, -17, 363563, 14617537]

theorem cell102Coefficient_decode (i : Fin 11) :
    signedAt cell102Coeff i = cell102CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell102Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell102Coeff i : ℝ)/10^8 ≤
      cell102Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9158194/10^7) (9169792/10^7) i := by
  simp only [cell102Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell102Parameters 11
    9158194 9169792 cell102CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell102Certificate : CellCertificate ⟨11, by decide⟩ ⟨102, by decide⟩ where
  parameters := cell102Parameters
  coeff := cell102Coeff
  data := cell102Rows
  rows := 338
  parameters_valid := cell102Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell102Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell102Coefficient_bound hm hQ i


def cell103CoefficientIntegers : Fin 11 → ℤ := ![-799751531, 41008199, 61775030, -69605393, 253455159, 45833333, 54166666, 29, -17, 1007845, 14541979]

theorem cell103Coefficient_decode (i : Fin 11) :
    signedAt cell103Coeff i = cell103CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell103Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell103Coeff i : ℝ)/10^8 ≤
      cell103Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9169792/10^7) (9181389/10^7) i := by
  simp only [cell103Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell103Parameters 11
    9169792 9181389 cell103CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell103Certificate : CellCertificate ⟨11, by decide⟩ ⟨103, by decide⟩ where
  parameters := cell103Parameters
  coeff := cell103Coeff
  data := cell103Rows
  rows := 349
  parameters_valid := cell103Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell103Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell103Coefficient_bound hm hQ i


def cell104CoefficientIntegers : Fin 11 → ℤ := ![-799766512, 41013699, 61775030, -69575432, 253603828, 45833333, 54166666, 29, -17, 973983, 14548531]

theorem cell104Coefficient_decode (i : Fin 11) :
    signedAt cell104Coeff i = cell104CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell104Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell104Coeff i : ℝ)/10^8 ≤
      cell104Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9181389/10^7) (9192986/10^7) i := by
  simp only [cell104Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell104Parameters 11
    9181389 9192986 cell104CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell104Certificate : CellCertificate ⟨11, by decide⟩ ⟨104, by decide⟩ where
  parameters := cell104Parameters
  coeff := cell104Coeff
  data := cell104Rows
  rows := 356
  parameters_valid := cell104Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell104Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell104Coefficient_bound hm hQ i


def cell105CoefficientIntegers : Fin 11 → ℤ := ![-799781157, 41610599, 61775030, -70782967, 256359928, 45833333, 54166666, 29, -17, 1782716, 14455795]

theorem cell105Coefficient_decode (i : Fin 11) :
    signedAt cell105Coeff i = cell105CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell105Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell105Coeff i : ℝ)/10^8 ≤
      cell105Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9192986/10^7) (9204583/10^7) i := by
  simp only [cell105Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell105Parameters 11
    9192986 9204583 cell105CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell105Certificate : CellCertificate ⟨11, by decide⟩ ⟨105, by decide⟩ where
  parameters := cell105Parameters
  coeff := cell105Coeff
  data := cell105Rows
  rows := 376
  parameters_valid := cell105Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell105Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell105Coefficient_bound hm hQ i


def cell106CoefficientIntegers : Fin 11 → ℤ := ![-799795753, 41613599, 61775030, -70739056, 256541669, 45833333, 54166666, 29, -17, 1736700, 14461182]

theorem cell106Coefficient_decode (i : Fin 11) :
    signedAt cell106Coeff i = cell106CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell106Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell106Coeff i : ℝ)/10^8 ≤
      cell106Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9204583/10^7) (9216181/10^7) i := by
  simp only [cell106Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell106Parameters 11
    9204583 9216181 cell106CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell106Certificate : CellCertificate ⟨11, by decide⟩ ⟨106, by decide⟩ where
  parameters := cell106Parameters
  coeff := cell106Coeff
  data := cell106Rows
  rows := 416
  parameters_valid := cell106Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell106Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell106Coefficient_bound hm hQ i


def cell107CoefficientIntegers : Fin 11 → ℤ := ![-799810504, 41616699, 61775030, -70695229, 256723080, 45833333, 54166666, 29, -17, 1690741, 14466568]

theorem cell107Coefficient_decode (i : Fin 11) :
    signedAt cell107Coeff i = cell107CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell107Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell107Coeff i : ℝ)/10^8 ≤
      cell107Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9216181/10^7) (9227778/10^7) i := by
  simp only [cell107Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell107Parameters 11
    9216181 9227778 cell107CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell107Certificate : CellCertificate ⟨11, by decide⟩ ⟨107, by decide⟩ where
  parameters := cell107Parameters
  coeff := cell107Coeff
  data := cell107Rows
  rows := 454
  parameters_valid := cell107Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell107Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell107Coefficient_bound hm hQ i


def cell108CoefficientIntegers : Fin 11 → ℤ := ![-799822904, 48715399, 61775030, -193425286, 613466464, 45833333, 54166666, -1, -1, 119795986, 947916]

theorem cell108Coefficient_decode (i : Fin 11) :
    signedAt cell108Coeff i = cell108CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell108Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell108Coeff i : ℝ)/10^8 ≤
      cell108Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9227778/10^7) (9239375/10^7) i := by
  simp only [cell108Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell108Parameters 11
    9227778 9239375 cell108CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell108Certificate : CellCertificate ⟨11, by decide⟩ ⟨108, by decide⟩ where
  parameters := cell108Parameters
  coeff := cell108Coeff
  data := cell108Rows
  rows := 168
  parameters_valid := cell108Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell108Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell108Coefficient_bound hm hQ i


def cell109CoefficientIntegers : Fin 11 → ℤ := ![-799830388, 49747299, 61775030, -194208530, 614237438, 45833333, 54166666, -1, -1, 119869771, 1760416]

theorem cell109Coefficient_decode (i : Fin 11) :
    signedAt cell109Coeff i = cell109CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell109Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell109Coeff i : ℝ)/10^8 ≤
      cell109Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9239375/10^7) (9250972/10^7) i := by
  simp only [cell109Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell109Parameters 11
    9239375 9250972 cell109CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell109Certificate : CellCertificate ⟨11, by decide⟩ ⟨109, by decide⟩ where
  parameters := cell109Parameters
  coeff := cell109Coeff
  data := cell109Rows
  rows := 180
  parameters_valid := cell109Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell109Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell109Coefficient_bound hm hQ i


def cell110CoefficientIntegers : Fin 11 → ℤ := ![-799836470, 55639099, 61775030, -89774256, 286207219, 45833333, 54166666, 30, -17, 11130580, 24862937]

theorem cell110Coefficient_decode (i : Fin 11) :
    signedAt cell110Coeff i = cell110CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell110Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell110Coeff i : ℝ)/10^8 ≤
      cell110Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9250972/10^7) (9262569/10^7) i := by
  simp only [cell110Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell110Parameters 11
    9250972 9262569 cell110CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell110Certificate : CellCertificate ⟨11, by decide⟩ ⟨110, by decide⟩ where
  parameters := cell110Parameters
  coeff := cell110Coeff
  data := cell110Rows
  rows := 483
  parameters_valid := cell110Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell110Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell110Coefficient_bound hm hQ i


def cell111CoefficientIntegers : Fin 11 → ℤ := ![-799840299, 55648499, 61775030, -89735993, 286409748, 45833333, 54166666, 30, -17, 11085736, 24873903]

theorem cell111Coefficient_decode (i : Fin 11) :
    signedAt cell111Coeff i = cell111CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell111Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell111Coeff i : ℝ)/10^8 ≤
      cell111Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9262569/10^7) (9274167/10^7) i := by
  simp only [cell111Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell111Parameters 11
    9262569 9274167 cell111CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell111Certificate : CellCertificate ⟨11, by decide⟩ ⟨111, by decide⟩ where
  parameters := cell111Parameters
  coeff := cell111Coeff
  data := cell111Rows
  rows := 496
  parameters_valid := cell111Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell111Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell111Coefficient_bound hm hQ i


def cell112CoefficientIntegers : Fin 11 → ℤ := ![-799844308, 55657899, 61775030, -89697693, 286612195, 45833333, 54166666, 30, -17, 11040932, 24884849]

theorem cell112Coefficient_decode (i : Fin 11) :
    signedAt cell112Coeff i = cell112CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell112Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell112Coeff i : ℝ)/10^8 ≤
      cell112Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9274167/10^7) (9285764/10^7) i := by
  simp only [cell112Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell112Parameters 11
    9274167 9285764 cell112CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell112Certificate : CellCertificate ⟨11, by decide⟩ ⟨112, by decide⟩ where
  parameters := cell112Parameters
  coeff := cell112Coeff
  data := cell112Rows
  rows := 514
  parameters_valid := cell112Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell112Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell112Coefficient_bound hm hQ i


def cell113CoefficientIntegers : Fin 11 → ℤ := ![-799848398, 55667299, 61775030, -89659452, 286814499, 45833333, 54166666, 30, -17, 10996157, 24895775]

theorem cell113Coefficient_decode (i : Fin 11) :
    signedAt cell113Coeff i = cell113CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell113Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell113Coeff i : ℝ)/10^8 ≤
      cell113Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9285764/10^7) (9297361/10^7) i := by
  simp only [cell113Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell113Parameters 11
    9285764 9297361 cell113CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell113Certificate : CellCertificate ⟨11, by decide⟩ ⟨113, by decide⟩ where
  parameters := cell113Parameters
  coeff := cell113Coeff
  data := cell113Rows
  rows := 539
  parameters_valid := cell113Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell113Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell113Coefficient_bound hm hQ i


def cell114CoefficientIntegers : Fin 11 → ℤ := ![-799852350, 56141899, 61775030, -90627413, 289139838, 45833333, 54166666, 30, -17, 11652255, 24758248]

theorem cell114Coefficient_decode (i : Fin 11) :
    signedAt cell114Coeff i = cell114CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell114Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell114Coeff i : ℝ)/10^8 ≤
      cell114Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9297361/10^7) (9308958/10^7) i := by
  simp only [cell114Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell114Parameters 11
    9297361 9308958 cell114CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell114Certificate : CellCertificate ⟨11, by decide⟩ ⟨114, by decide⟩ where
  parameters := cell114Parameters
  coeff := cell114Coeff
  data := cell114Rows
  rows := 577
  parameters_valid := cell114Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell114Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell114Coefficient_bound hm hQ i


def cell115CoefficientIntegers : Fin 11 → ℤ := ![-799856377, 56151299, 61775030, -90588809, 289342242, 45833333, 54166666, 30, -17, 11607200, 24769298]

theorem cell115Coefficient_decode (i : Fin 11) :
    signedAt cell115Coeff i = cell115CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell115Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell115Coeff i : ℝ)/10^8 ≤
      cell115Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9308958/10^7) (9320556/10^7) i := by
  simp only [cell115Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell115Parameters 11
    9308958 9320556 cell115CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell115Certificate : CellCertificate ⟨11, by decide⟩ ⟨115, by decide⟩ where
  parameters := cell115Parameters
  coeff := cell115Coeff
  data := cell115Rows
  rows := 625
  parameters_valid := cell115Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell115Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell115Coefficient_bound hm hQ i


def cell116CoefficientIntegers : Fin 11 → ℤ := ![-799860108, 57028199, 61775030, -92411599, 293467865, 45833333, 54166666, 30, -17, 12855606, 24506724]

theorem cell116Coefficient_decode (i : Fin 11) :
    signedAt cell116Coeff i = cell116CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell116Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell116Coeff i : ℝ)/10^8 ≤
      cell116Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9320556/10^7) (9332153/10^7) i := by
  simp only [cell116Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell116Parameters 11
    9320556 9332153 cell116CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell116Certificate : CellCertificate ⟨11, by decide⟩ ⟨116, by decide⟩ where
  parameters := cell116Parameters
  coeff := cell116Coeff
  data := cell116Rows
  rows := 662
  parameters_valid := cell116Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell116Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell116Coefficient_bound hm hQ i


def cell117CoefficientIntegers : Fin 11 → ℤ := ![-799863618, 57037599, 61775030, -92372598, 293670909, 45833333, 54166666, 30, -17, 12810078, 24518015]

theorem cell117Coefficient_decode (i : Fin 11) :
    signedAt cell117Coeff i = cell117CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell117Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell117Coeff i : ℝ)/10^8 ≤
      cell117Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9332153/10^7) (9343750/10^7) i := by
  simp only [cell117Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell117Parameters 11
    9332153 9343750 cell117CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell117Certificate : CellCertificate ⟨11, by decide⟩ ⟨117, by decide⟩ where
  parameters := cell117Parameters
  coeff := cell117Coeff
  data := cell117Rows
  rows := 743
  parameters_valid := cell117Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell117Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell117Coefficient_bound hm hQ i


def cell118CoefficientIntegers : Fin 11 → ℤ := ![-799867226, 57046899, 61775030, -92333586, 293873925, 45833333, 54166666, 30, -17, 12764594, 24529279]

theorem cell118Coefficient_decode (i : Fin 11) :
    signedAt cell118Coeff i = cell118CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell118Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell118Coeff i : ℝ)/10^8 ≤
      cell118Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9343750/10^7) (9355347/10^7) i := by
  simp only [cell118Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell118Parameters 11
    9343750 9355347 cell118CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell118Certificate : CellCertificate ⟨11, by decide⟩ ⟨118, by decide⟩ where
  parameters := cell118Parameters
  coeff := cell118Coeff
  data := cell118Rows
  rows := 874
  parameters_valid := cell118Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell118Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell118Coefficient_bound hm hQ i


def cell119CoefficientIntegers : Fin 11 → ℤ := ![-799869350, 58817299, 61775030, -94785992, 298399083, 45833333, 54166666, 30, -17, 14007819, 25638692]

theorem cell119Coefficient_decode (i : Fin 11) :
    signedAt cell119Coeff i = cell119CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell119Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell119Coeff i : ℝ)/10^8 ≤
      cell119Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9355347/10^7) (9366944/10^7) i := by
  simp only [cell119Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell119Parameters 11
    9355347 9366944 cell119CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell119Certificate : CellCertificate ⟨11, by decide⟩ ⟨119, by decide⟩ where
  parameters := cell119Parameters
  coeff := cell119Coeff
  data := cell119Rows
  rows := 971
  parameters_valid := cell119Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell119Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell119Coefficient_bound hm hQ i


def cell120CoefficientIntegers : Fin 11 → ℤ := ![-799871162, 59603799, 61775030, -120596052, 376515086, 45833333, 54166666, 30, -17, 39382479, 20544151]

theorem cell120Coefficient_decode (i : Fin 11) :
    signedAt cell120Coeff i = cell120CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell120Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell120Coeff i : ℝ)/10^8 ≤
      cell120Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9366944/10^7) (9378542/10^7) i := by
  simp only [cell120Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell120Parameters 11
    9366944 9378542 cell120CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell120Certificate : CellCertificate ⟨11, by decide⟩ ⟨120, by decide⟩ where
  parameters := cell120Parameters
  coeff := cell120Coeff
  data := cell120Rows
  rows := 725
  parameters_valid := cell120Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell120Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell120Coefficient_bound hm hQ i


def cell121CoefficientIntegers : Fin 11 → ℤ := ![-799872784, 60710899, 61775030, -97449016, 303199071, 45833333, 54166666, 30, -17, 15377583, 26809551]

theorem cell121Coefficient_decode (i : Fin 11) :
    signedAt cell121Coeff i = cell121CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell121Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell121Coeff i : ℝ)/10^8 ≤
      cell121Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9378542/10^7) (9390139/10^7) i := by
  simp only [cell121Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell121Parameters 11
    9378542 9390139 cell121CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell121Certificate : CellCertificate ⟨11, by decide⟩ ⟨121, by decide⟩ where
  parameters := cell121Parameters
  coeff := cell121Coeff
  data := cell121Rows
  rows := 1419
  parameters_valid := cell121Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell121Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell121Coefficient_bound hm hQ i


def cell122CoefficientIntegers : Fin 11 → ℤ := ![-799873614, 61886899, 61775030, -99315656, 306785325, 45833333, 54166666, 30, -17, 16451668, 27245880]

theorem cell122Coefficient_decode (i : Fin 11) :
    signedAt cell122Coeff i = cell122CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell122Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell122Coeff i : ℝ)/10^8 ≤
      cell122Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9390139/10^7) (9401736/10^7) i := by
  simp only [cell122Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell122Parameters 11
    9390139 9401736 cell122CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell122Certificate : CellCertificate ⟨11, by decide⟩ ⟨122, by decide⟩ where
  parameters := cell122Parameters
  coeff := cell122Coeff
  data := cell122Rows
  rows := 1693
  parameters_valid := cell122Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell122Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell122Coefficient_bound hm hQ i


def cell123CoefficientIntegers : Fin 11 → ℤ := ![-799873565, 62601399, 61775030, -100499274, 309313071, 45833333, 54166666, 30, -17, 17157925, 27399051]

theorem cell123Coefficient_decode (i : Fin 11) :
    signedAt cell123Coeff i = cell123CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell123Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell123Coeff i : ℝ)/10^8 ≤
      cell123Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9401736/10^7) (9413333/10^7) i := by
  simp only [cell123Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell123Parameters 11
    9401736 9413333 cell123CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell123Certificate : CellCertificate ⟨11, by decide⟩ ⟨123, by decide⟩ where
  parameters := cell123Parameters
  coeff := cell123Coeff
  data := cell123Rows
  rows := 1670
  parameters_valid := cell123Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell123Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell123Coefficient_bound hm hQ i


def cell124CoefficientIntegers : Fin 11 → ℤ := ![-799873343, 63294599, 61775030, -101615261, 311647121, 45833333, 54166666, 30, -17, 17809221, 27596768]

theorem cell124Coefficient_decode (i : Fin 11) :
    signedAt cell124Coeff i = cell124CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell124Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell124Coeff i : ℝ)/10^8 ≤
      cell124Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9413333/10^7) (9424931/10^7) i := by
  simp only [cell124Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell124Parameters 11
    9413333 9424931 cell124CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell124Certificate : CellCertificate ⟨11, by decide⟩ ⟨124, by decide⟩ where
  parameters := cell124Parameters
  coeff := cell124Coeff
  data := cell124Rows
  rows := 1651
  parameters_valid := cell124Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell124Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell124Coefficient_bound hm hQ i


def cell125CoefficientIntegers : Fin 11 → ℤ := ![-799872433, 64116599, 61775030, -102813193, 313913632, 45833333, 54166666, 30, -17, 18448682, 28033181]

theorem cell125Coefficient_decode (i : Fin 11) :
    signedAt cell125Coeff i = cell125CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell125Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell125Coeff i : ℝ)/10^8 ≤
      cell125Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9424931/10^7) (9436528/10^7) i := by
  simp only [cell125Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell125Parameters 11
    9424931 9436528 cell125CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell125Certificate : CellCertificate ⟨11, by decide⟩ ⟨125, by decide⟩ where
  parameters := cell125Parameters
  coeff := cell125Coeff
  data := cell125Rows
  rows := 1278
  parameters_valid := cell125Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell125Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell125Coefficient_bound hm hQ i


def cell126CoefficientIntegers : Fin 11 → ℤ := ![-799870291, 64967699, 61775030, -205019156, 627344250, 45833333, 54166666, -1, -1, 120622250, 2369791]

theorem cell126Coefficient_decode (i : Fin 11) :
    signedAt cell126Coeff i = cell126CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell126Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell126Coeff i : ℝ)/10^8 ≤
      cell126Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9436528/10^7) (9448125/10^7) i := by
  simp only [cell126Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell126Parameters 11
    9436528 9448125 cell126CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell126Certificate : CellCertificate ⟨11, by decide⟩ ⟨126, by decide⟩ where
  parameters := cell126Parameters
  coeff := cell126Coeff
  data := cell126Rows
  rows := 494
  parameters_valid := cell126Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell126Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell126Coefficient_bound hm hQ i


def cell127CoefficientIntegers : Fin 11 → ℤ := ![-799871384, 67928699, 61775030, -108068235, 322618794, 45833333, 54166666, 30, -17, 21090568, 30662111]

theorem cell127Coefficient_decode (i : Fin 11) :
    signedAt cell127Coeff i = cell127CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell127Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell127Coeff i : ℝ)/10^8 ≤
      cell127Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9448125/10^7) (9459722/10^7) i := by
  simp only [cell127Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell127Parameters 11
    9448125 9459722 cell127CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell127Certificate : CellCertificate ⟨11, by decide⟩ ⟨127, by decide⟩ where
  parameters := cell127Parameters
  coeff := cell127Coeff
  data := cell127Rows
  rows := 1150
  parameters_valid := cell127Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell127Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell127Coefficient_bound hm hQ i


def cell128CoefficientIntegers : Fin 11 → ℤ := ![-799867139, 68683399, 61775030, -109621736, 326233270, 45833333, 54166666, 30, -17, 22159333, 30364410]

theorem cell128Coefficient_decode (i : Fin 11) :
    signedAt cell128Coeff i = cell128CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell128Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell128Coeff i : ℝ)/10^8 ≤
      cell128Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9459722/10^7) (9471319/10^7) i := by
  simp only [cell128Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell128Parameters 11
    9459722 9471319 cell128CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell128Certificate : CellCertificate ⟨11, by decide⟩ ⟨128, by decide⟩ where
  parameters := cell128Parameters
  coeff := cell128Coeff
  data := cell128Rows
  rows := 827
  parameters_valid := cell128Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell128Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell128Coefficient_bound hm hQ i


def cell129CoefficientIntegers : Fin 11 → ℤ := ![-799868793, 72238899, 61775030, -115160624, 335929689, 45833333, 54166666, 30, -17, 25291390, 32034611]

theorem cell129Coefficient_decode (i : Fin 11) :
    signedAt cell129Coeff i = cell129CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell129Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell129Coeff i : ℝ)/10^8 ≤
      cell129Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9471319/10^7) (9482917/10^7) i := by
  simp only [cell129Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell129Parameters 11
    9471319 9482917 cell129CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell129Certificate : CellCertificate ⟨11, by decide⟩ ⟨129, by decide⟩ where
  parameters := cell129Parameters
  coeff := cell129Coeff
  data := cell129Rows
  rows := 934
  parameters_valid := cell129Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell129Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell129Coefficient_bound hm hQ i


def cell130CoefficientIntegers : Fin 11 → ℤ := ![-799861672, 72256099, 61775030, -115146574, 336215115, 45833333, 54166666, 30, -17, 25265612, 32047227]

theorem cell130Coefficient_decode (i : Fin 11) :
    signedAt cell130Coeff i = cell130CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell130Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell130Coeff i : ℝ)/10^8 ≤
      cell130Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9482917/10^7) (9494514/10^7) i := by
  simp only [cell130Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell130Parameters 11
    9482917 9494514 cell130CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell130Certificate : CellCertificate ⟨11, by decide⟩ ⟨130, by decide⟩ where
  parameters := cell130Parameters
  coeff := cell130Coeff
  data := cell130Rows
  rows := 707
  parameters_valid := cell130Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell130Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell130Coefficient_bound hm hQ i


def cell131CoefficientIntegers : Fin 11 → ℤ := ![-799854548, 72273199, 61775030, -115132580, 336500387, 45833333, 54166666, 30, -17, 25239846, 32059824]

theorem cell131Coefficient_decode (i : Fin 11) :
    signedAt cell131Coeff i = cell131CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell131Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell131Coeff i : ℝ)/10^8 ≤
      cell131Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9494514/10^7) (9506111/10^7) i := by
  simp only [cell131Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell131Parameters 11
    9494514 9506111 cell131CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell131Certificate : CellCertificate ⟨11, by decide⟩ ⟨131, by decide⟩ where
  parameters := cell131Parameters
  coeff := cell131Coeff
  data := cell131Rows
  rows := 601
  parameters_valid := cell131Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell131Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell131Coefficient_bound hm hQ i


def cell132CoefficientIntegers : Fin 11 → ℤ := ![-799846675, 73567199, 61775030, -119865569, 348885300, 45833333, 54166666, 30, -17, 29163589, 30863204]

theorem cell132Coefficient_decode (i : Fin 11) :
    signedAt cell132Coeff i = cell132CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell132Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell132Coeff i : ℝ)/10^8 ≤
      cell132Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9506111/10^7) (9517708/10^7) i := by
  simp only [cell132Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell132Parameters 11
    9506111 9517708 cell132CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell132Certificate : CellCertificate ⟨11, by decide⟩ ⟨132, by decide⟩ where
  parameters := cell132Parameters
  coeff := cell132Coeff
  data := cell132Rows
  rows := 490
  parameters_valid := cell132Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell132Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell132Coefficient_bound hm hQ i


def cell133CoefficientIntegers : Fin 11 → ℤ := ![-799838860, 73585599, 61775030, -119853067, 349179770, 45833333, 54166666, 30, -17, 29138506, 30876295]

theorem cell133Coefficient_decode (i : Fin 11) :
    signedAt cell133Coeff i = cell133CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell133Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell133Coeff i : ℝ)/10^8 ≤
      cell133Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9517708/10^7) (9529306/10^7) i := by
  simp only [cell133Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell133Parameters 11
    9517708 9529306 cell133CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell133Certificate : CellCertificate ⟨11, by decide⟩ ⟨133, by decide⟩ where
  parameters := cell133Parameters
  coeff := cell133Coeff
  data := cell133Rows
  rows := 452
  parameters_valid := cell133Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell133Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell133Coefficient_bound hm hQ i


def cell134CoefficientIntegers : Fin 11 → ℤ := ![-799831099, 73603999, 61775030, -119840622, 349474147, 45833333, 54166666, 30, -17, 29113433, 30889367]

theorem cell134Coefficient_decode (i : Fin 11) :
    signedAt cell134Coeff i = cell134CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell134Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell134Coeff i : ℝ)/10^8 ≤
      cell134Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9529306/10^7) (9540903/10^7) i := by
  simp only [cell134Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell134Parameters 11
    9529306 9540903 cell134CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell134Certificate : CellCertificate ⟨11, by decide⟩ ⟨134, by decide⟩ where
  parameters := cell134Parameters
  coeff := cell134Coeff
  data := cell134Rows
  rows := 429
  parameters_valid := cell134Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell134Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell134Coefficient_bound hm hQ i


def cell135CoefficientIntegers : Fin 11 → ℤ := ![-799822040, 74964299, 61775030, -124665781, 362047978, 45833333, 54166666, 30, -17, 33089258, 29679722]

theorem cell135Coefficient_decode (i : Fin 11) :
    signedAt cell135Coeff i = cell135CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell135Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell135Coeff i : ℝ)/10^8 ≤
      cell135Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9540903/10^7) (9552500/10^7) i := by
  simp only [cell135Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell135Parameters 11
    9540903 9552500 cell135CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell135Certificate : CellCertificate ⟨11, by decide⟩ ⟨135, by decide⟩ where
  parameters := cell135Parameters
  coeff := cell135Coeff
  data := cell135Rows
  rows := 388
  parameters_valid := cell135Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell135Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell135Coefficient_bound hm hQ i


def cell136CoefficientIntegers : Fin 11 → ℤ := ![-799815721, 75112099, 61775030, -124987747, 361571390, 45833333, 54166666, 31, -17, 33310396, 29770884]

theorem cell136Coefficient_decode (i : Fin 11) :
    signedAt cell136Coeff i = cell136CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell136Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell136Coeff i : ℝ)/10^8 ≤
      cell136Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9552500/10^7) (9564097/10^7) i := by
  simp only [cell136Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell136Parameters 11
    9552500 9564097 cell136CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell136Certificate : CellCertificate ⟨11, by decide⟩ ⟨136, by decide⟩ where
  parameters := cell136Parameters
  coeff := cell136Coeff
  data := cell136Rows
  rows := 374
  parameters_valid := cell136Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell136Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell136Coefficient_bound hm hQ i


def cell137CoefficientIntegers : Fin 11 → ℤ := ![-799806664, 75126499, 61775030, -124963335, 361906482, 45833333, 54166666, 31, -17, 33276102, 29781201]

theorem cell137Coefficient_decode (i : Fin 11) :
    signedAt cell137Coeff i = cell137CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell137Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell137Coeff i : ℝ)/10^8 ≤
      cell137Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9564097/10^7) (9575694/10^7) i := by
  simp only [cell137Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell137Parameters 11
    9564097 9575694 cell137CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell137Certificate : CellCertificate ⟨11, by decide⟩ ⟨137, by decide⟩ where
  parameters := cell137Parameters
  coeff := cell137Coeff
  data := cell137Rows
  rows := 356
  parameters_valid := cell137Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell137Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell137Coefficient_bound hm hQ i


def cell138CoefficientIntegers : Fin 11 → ℤ := ![-799797153, 75767699, 61775030, -127112799, 367649482, 45833333, 54166666, 31, -17, 35025278, 29254977]

theorem cell138Coefficient_decode (i : Fin 11) :
    signedAt cell138Coeff i = cell138CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell138Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell138Coeff i : ℝ)/10^8 ≤
      cell138Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9575694/10^7) (9587292/10^7) i := by
  simp only [cell138Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell138Parameters 11
    9575694 9587292 cell138CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell138Certificate : CellCertificate ⟨11, by decide⟩ ⟨138, by decide⟩ where
  parameters := cell138Parameters
  coeff := cell138Coeff
  data := cell138Rows
  rows := 333
  parameters_valid := cell138Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell138Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell138Coefficient_bound hm hQ i


def cell139CoefficientIntegers : Fin 11 → ℤ := ![-799787889, 75782499, 61775030, -127088843, 367991233, 45833333, 54166666, 31, -17, 34991174, 29265237]

theorem cell139Coefficient_decode (i : Fin 11) :
    signedAt cell139Coeff i = cell139CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell139Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell139Coeff i : ℝ)/10^8 ≤
      cell139Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9587292/10^7) (9598889/10^7) i := by
  simp only [cell139Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell139Parameters 11
    9587292 9598889 cell139CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell139Certificate : CellCertificate ⟨11, by decide⟩ ⟨139, by decide⟩ where
  parameters := cell139Parameters
  coeff := cell139Coeff
  data := cell139Rows
  rows := 322
  parameters_valid := cell139Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell139Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell139Coefficient_bound hm hQ i


def cell140CoefficientIntegers : Fin 11 → ℤ := ![-799777766, 77443399, 61775030, -132600216, 382018504, 45833333, 54166666, 31, -17, 39468882, 27921016]

theorem cell140Coefficient_decode (i : Fin 11) :
    signedAt cell140Coeff i = cell140CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell140Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell140Coeff i : ℝ)/10^8 ≤
      cell140Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9598889/10^7) (9610486/10^7) i := by
  simp only [cell140Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell140Parameters 11
    9598889 9610486 cell140CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell140Certificate : CellCertificate ⟨11, by decide⟩ ⟨140, by decide⟩ where
  parameters := cell140Parameters
  coeff := cell140Coeff
  data := cell140Rows
  rows := 299
  parameters_valid := cell140Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell140Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell140Coefficient_bound hm hQ i


def cell141CoefficientIntegers : Fin 11 → ℤ := ![-799757365, 81515299, 61775030, -218951173, 638909049, 45833333, 54166666, -1, -1, 123820443, 2572916]

theorem cell141Coefficient_decode (i : Fin 11) :
    signedAt cell141Coeff i = cell141CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell141Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell141Coeff i : ℝ)/10^8 ≤
      cell141Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9610486/10^7) (9622083/10^7) i := by
  simp only [cell141Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell141Parameters 11
    9610486 9622083 cell141CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell141Certificate : CellCertificate ⟨11, by decide⟩ ⟨141, by decide⟩ where
  parameters := cell141Parameters
  coeff := cell141Coeff
  data := cell141Rows
  rows := 166
  parameters_valid := cell141Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell141Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell141Coefficient_bound hm hQ i


def cell142CoefficientIntegers : Fin 11 → ℤ := ![-799743787, 81565299, 61775030, -219058228, 639680022, 45833333, 54166666, -1, -1, 123894228, 2572916]

theorem cell142Coefficient_decode (i : Fin 11) :
    signedAt cell142Coeff i = cell142CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell142Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell142Coeff i : ℝ)/10^8 ≤
      cell142Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9622083/10^7) (9633681/10^7) i := by
  simp only [cell142Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell142Parameters 11
    9622083 9633681 cell142CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell142Certificate : CellCertificate ⟨11, by decide⟩ ⟨142, by decide⟩ where
  parameters := cell142Parameters
  coeff := cell142Coeff
  data := cell142Rows
  rows := 160
  parameters_valid := cell142Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell142Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell142Coefficient_bound hm hQ i


def cell143CoefficientIntegers : Fin 11 → ℤ := ![-799727511, 85812199, 61775030, -221895882, 640451062, 45833333, 54166666, -1, -1, 123968012, 3385416]

theorem cell143Coefficient_decode (i : Fin 11) :
    signedAt cell143Coeff i = cell143CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell143Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell143Coeff i : ℝ)/10^8 ≤
      cell143Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9633681/10^7) (9645278/10^7) i := by
  simp only [cell143Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell143Parameters 11
    9633681 9645278 cell143CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell143Certificate : CellCertificate ⟨11, by decide⟩ ⟨143, by decide⟩ where
  parameters := cell143Parameters
  coeff := cell143Coeff
  data := cell143Rows
  rows := 152
  parameters_valid := cell143Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell143Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell143Coefficient_bound hm hQ i


def cell144CoefficientIntegers : Fin 11 → ℤ := ![-799718034, 89036699, 61775030, -153456134, 423479017, 45833333, 54166666, 31, -17, 52566600, 31604279]

theorem cell144Coefficient_decode (i : Fin 11) :
    signedAt cell144Coeff i = cell144CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell144Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell144Coeff i : ℝ)/10^8 ≤
      cell144Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9645278/10^7) (9656875/10^7) i := by
  simp only [cell144Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell144Parameters 11
    9645278 9656875 cell144CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell144Certificate : CellCertificate ⟨11, by decide⟩ ⟨144, by decide⟩ where
  parameters := cell144Parameters
  coeff := cell144Coeff
  data := cell144Rows
  rows := 243
  parameters_valid := cell144Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell144Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell144Coefficient_bound hm hQ i


def cell145CoefficientIntegers : Fin 11 → ℤ := ![-799699283, 89068299, 61775030, -153461554, 423844106, 45833333, 54166666, 31, -17, 52550602, 31622929]

theorem cell145Coefficient_decode (i : Fin 11) :
    signedAt cell145Coeff i = cell145CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell145Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell145Coeff i : ℝ)/10^8 ≤
      cell145Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9656875/10^7) (9668472/10^7) i := by
  simp only [cell145Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell145Parameters 11
    9656875 9668472 cell145CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell145Certificate : CellCertificate ⟨11, by decide⟩ ⟨145, by decide⟩ where
  parameters := cell145Parameters
  coeff := cell145Coeff
  data := cell145Rows
  rows := 233
  parameters_valid := cell145Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell145Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell145Coefficient_bound hm hQ i


def cell146CoefficientIntegers : Fin 11 → ℤ := ![-799679265, 90452999, 61775030, -158579579, 437338248, 45833333, 54166666, 31, -17, 56839111, 29944129]

theorem cell146Coefficient_decode (i : Fin 11) :
    signedAt cell146Coeff i = cell146CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell146Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell146Coeff i : ℝ)/10^8 ≤
      cell146Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9668472/10^7) (9680069/10^7) i := by
  simp only [cell146Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell146Parameters 11
    9668472 9680069 cell146CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell146Certificate : CellCertificate ⟨11, by decide⟩ ⟨146, by decide⟩ where
  parameters := cell146Parameters
  coeff := cell146Coeff
  data := cell146Rows
  rows := 229
  parameters_valid := cell146Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell146Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell146Coefficient_bound hm hQ i


def cell147CoefficientIntegers : Fin 11 → ℤ := ![-799659633, 90486499, 61775030, -158588382, 437717425, 45833333, 54166666, 31, -17, 56825183, 29962904]

theorem cell147Coefficient_decode (i : Fin 11) :
    signedAt cell147Coeff i = cell147CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell147Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell147Coeff i : ℝ)/10^8 ≤
      cell147Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9680069/10^7) (9691667/10^7) i := by
  simp only [cell147Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell147Parameters 11
    9680069 9691667 cell147CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell147Certificate : CellCertificate ⟨11, by decide⟩ ⟨147, by decide⟩ where
  parameters := cell147Parameters
  coeff := cell147Coeff
  data := cell147Rows
  rows := 221
  parameters_valid := cell147Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell147Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell147Coefficient_bound hm hQ i


def cell148CoefficientIntegers : Fin 11 → ℤ := ![-799640004, 90519999, 61775030, -158597302, 438096396, 45833333, 54166666, 31, -17, 56811288, 29981666]

theorem cell148Coefficient_decode (i : Fin 11) :
    signedAt cell148Coeff i = cell148CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell148Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell148Coeff i : ℝ)/10^8 ≤
      cell148Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9691667/10^7) (9703264/10^7) i := by
  simp only [cell148Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell148Parameters 11
    9691667 9703264 cell148CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell148Certificate : CellCertificate ⟨11, by decide⟩ ⟨148, by decide⟩ where
  parameters := cell148Parameters
  coeff := cell148Coeff
  data := cell148Rows
  rows := 214
  parameters_valid := cell148Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell148Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell148Coefficient_bound hm hQ i


def cell149CoefficientIntegers : Fin 11 → ℤ := ![-799620092, 90989499, 61775030, -160189954, 442519392, 45833333, 54166666, 31, -17, 58120926, 29479416]

theorem cell149Coefficient_decode (i : Fin 11) :
    signedAt cell149Coeff i = cell149CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell149Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell149Coeff i : ℝ)/10^8 ≤
      cell149Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9703264/10^7) (9714861/10^7) i := by
  simp only [cell149Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell149Parameters 11
    9703264 9714861 cell149CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell149Certificate : CellCertificate ⟨11, by decide⟩ ⟨149, by decide⟩ where
  parameters := cell149Parameters
  coeff := cell149Coeff
  data := cell149Rows
  rows := 202
  parameters_valid := cell149Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell149Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell149Coefficient_bound hm hQ i


def cell150CoefficientIntegers : Fin 11 → ℤ := ![-799600388, 91023999, 61775030, -160201531, 442906827, 45833333, 54166666, 31, -17, 58109133, 29497616]

theorem cell150Coefficient_decode (i : Fin 11) :
    signedAt cell150Coeff i = cell150CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell150Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell150Coeff i : ℝ)/10^8 ≤
      cell150Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9714861/10^7) (9726458/10^7) i := by
  simp only [cell150Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell150Parameters 11
    9714861 9726458 cell150CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell150Certificate : CellCertificate ⟨11, by decide⟩ ⟨150, by decide⟩ where
  parameters := cell150Parameters
  coeff := cell150Coeff
  data := cell150Rows
  rows := 198
  parameters_valid := cell150Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell150Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell150Coefficient_bound hm hQ i


def cell151CoefficientIntegers : Fin 11 → ℤ := ![-799580816, 91058499, 61775030, -160213037, 443294022, 45833333, 54166666, 31, -17, 58097317, 29515804]

theorem cell151Coefficient_decode (i : Fin 11) :
    signedAt cell151Coeff i = cell151CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell151Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell151Coeff i : ℝ)/10^8 ≤
      cell151Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9726458/10^7) (9738056/10^7) i := by
  simp only [cell151Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell151Parameters 11
    9726458 9738056 cell151CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell151Certificate : CellCertificate ⟨11, by decide⟩ ⟨151, by decide⟩ where
  parameters := cell151Parameters
  coeff := cell151Coeff
  data := cell151Rows
  rows := 192
  parameters_valid := cell151Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell151Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell151Coefficient_bound hm hQ i


def cell152CoefficientIntegers : Fin 11 → ℤ := ![-799559412, 93156399, 61775030, -167375081, 461799941, 45833333, 54166666, 31, -17, 64004460, 27208191]

theorem cell152Coefficient_decode (i : Fin 11) :
    signedAt cell152Coeff i = cell152CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell152Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell152Coeff i : ℝ)/10^8 ≤
      cell152Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9738056/10^7) (9749653/10^7) i := by
  simp only [cell152Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell152Parameters 11
    9738056 9749653 cell152CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell152Certificate : CellCertificate ⟨11, by decide⟩ ⟨152, by decide⟩ where
  parameters := cell152Parameters
  coeff := cell152Coeff
  data := cell152Rows
  rows := 181
  parameters_valid := cell152Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell152Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell152Coefficient_bound hm hQ i


def cell153CoefficientIntegers : Fin 11 → ℤ := ![-799538488, 93193599, 61775030, -167391261, 462206479, 45833333, 54166666, 31, -17, 63995530, 27226579]

theorem cell153Coefficient_decode (i : Fin 11) :
    signedAt cell153Coeff i = cell153CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell153Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell153Coeff i : ℝ)/10^8 ≤
      cell153Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9749653/10^7) (9761250/10^7) i := by
  simp only [cell153Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell153Parameters 11
    9749653 9761250 cell153CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell153Certificate : CellCertificate ⟨11, by decide⟩ ⟨153, by decide⟩ where
  parameters := cell153Parameters
  coeff := cell153Coeff
  data := cell153Rows
  rows := 177
  parameters_valid := cell153Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell153Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell153Coefficient_bound hm hQ i


def cell154CoefficientIntegers : Fin 11 → ℤ := ![-799516723, 95793099, 61775030, -175761416, 480918045, 45833333, 54166666, 31, -17, 70790011, 24900829]

theorem cell154Coefficient_decode (i : Fin 11) :
    signedAt cell154Coeff i = cell154CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell154Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell154Coeff i : ℝ)/10^8 ≤
      cell154Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9761250/10^7) (9772847/10^7) i := by
  simp only [cell154Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell154Parameters 11
    9761250 9772847 cell154CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell154Certificate : CellCertificate ⟨11, by decide⟩ ⟨154, by decide⟩ where
  parameters := cell154Parameters
  coeff := cell154Coeff
  data := cell154Rows
  rows := 174
  parameters_valid := cell154Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell154Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell154Coefficient_bound hm hQ i


def cell155CoefficientIntegers : Fin 11 → ℤ := ![-799493365, 95818599, 61775030, -175745089, 481387672, 45833333, 54166666, 31, -17, 70756462, 24913841]

theorem cell155Coefficient_decode (i : Fin 11) :
    signedAt cell155Coeff i = cell155CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell155Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell155Coeff i : ℝ)/10^8 ≤
      cell155Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9772847/10^7) (9784444/10^7) i := by
  simp only [cell155Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell155Parameters 11
    9772847 9784444 cell155CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell155Certificate : CellCertificate ⟨11, by decide⟩ ⟨155, by decide⟩ where
  parameters := cell155Parameters
  coeff := cell155Coeff
  data := cell155Rows
  rows := 166
  parameters_valid := cell155Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell155Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell155Coefficient_bound hm hQ i


def cell156CoefficientIntegers : Fin 11 → ℤ := ![-799470117, 95844199, 61775030, -175728924, 481857155, 45833333, 54166666, 31, -17, 70722945, 24926841]

theorem cell156Coefficient_decode (i : Fin 11) :
    signedAt cell156Coeff i = cell156CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell156Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell156Coeff i : ℝ)/10^8 ≤
      cell156Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9784444/10^7) (9796042/10^7) i := by
  simp only [cell156Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell156Parameters 11
    9784444 9796042 cell156CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell156Certificate : CellCertificate ⟨11, by decide⟩ ⟨156, by decide⟩ where
  parameters := cell156Parameters
  coeff := cell156Coeff
  data := cell156Rows
  rows := 164
  parameters_valid := cell156Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell156Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell156Coefficient_bound hm hQ i


def cell157CoefficientIntegers : Fin 11 → ℤ := ![-799445587, 98315099, 61775030, -183509111, 501586738, 45833333, 54166666, 31, -17, 77025787, 22482179]

theorem cell157Coefficient_decode (i : Fin 11) :
    signedAt cell157Coeff i = cell157CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell157Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell157Coeff i : ℝ)/10^8 ≤
      cell157Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9796042/10^7) (9807639/10^7) i := by
  simp only [cell157Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell157Parameters 11
    9796042 9807639 cell157CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell157Certificate : CellCertificate ⟨11, by decide⟩ ⟨157, by decide⟩ where
  parameters := cell157Parameters
  coeff := cell157Coeff
  data := cell157Rows
  rows := 162
  parameters_valid := cell157Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell157Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell157Coefficient_bound hm hQ i


def cell158CoefficientIntegers : Fin 11 → ℤ := ![-799433375, 106278699, 61775030, -197146601, 527433542, 45833333, 54166666, 31, -17, 85323838, 25428006]

theorem cell158Coefficient_decode (i : Fin 11) :
    signedAt cell158Coeff i = cell158CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell158Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell158Coeff i : ℝ)/10^8 ≤
      cell158Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9807639/10^7) (9819236/10^7) i := by
  simp only [cell158Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell158Parameters 11
    9807639 9819236 cell158CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell158Certificate : CellCertificate ⟨11, by decide⟩ ⟨158, by decide⟩ where
  parameters := cell158Parameters
  coeff := cell158Coeff
  data := cell158Rows
  rows := 163
  parameters_valid := cell158Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell158Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell158Coefficient_bound hm hQ i


def cell159CoefficientIntegers : Fin 11 → ℤ := ![-799402596, 106311999, 61775030, -197139009, 527965787, 45833333, 54166666, 31, -17, 85293834, 25443368]

theorem cell159Coefficient_decode (i : Fin 11) :
    signedAt cell159Coeff i = cell159CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell159Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell159Coeff i : ℝ)/10^8 ≤
      cell159Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9819236/10^7) (9830833/10^7) i := by
  simp only [cell159Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell159Parameters 11
    9819236 9830833 cell159CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell159Certificate : CellCertificate ⟨11, by decide⟩ ⟨159, by decide⟩ where
  parameters := cell159Parameters
  coeff := cell159Coeff
  data := cell159Rows
  rows := 156
  parameters_valid := cell159Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell159Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell159Coefficient_bound hm hQ i


def cell160CoefficientIntegers : Fin 11 → ℤ := ![-799371479, 106602899, 61775030, -198110529, 531045574, 45833333, 54166666, 31, -17, 86099040, 25031115]

theorem cell160Coefficient_decode (i : Fin 11) :
    signedAt cell160Coeff i = cell160CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell160Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell160Coeff i : ℝ)/10^8 ≤
      cell160Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9830833/10^7) (9842431/10^7) i := by
  simp only [cell160Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell160Parameters 11
    9830833 9842431 cell160CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell160Certificate : CellCertificate ⟨11, by decide⟩ ⟨160, by decide⟩ where
  parameters := cell160Parameters
  coeff := cell160Coeff
  data := cell160Rows
  rows := 152
  parameters_valid := cell160Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell160Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell160Coefficient_bound hm hQ i


def cell161CoefficientIntegers : Fin 11 → ℤ := ![-799340759, 106636899, 61775030, -198105336, 531586155, 45833333, 54166666, 31, -17, 86070905, 25045520]

theorem cell161Coefficient_decode (i : Fin 11) :
    signedAt cell161Coeff i = cell161CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell161Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell161Coeff i : ℝ)/10^8 ≤
      cell161Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9842431/10^7) (9854028/10^7) i := by
  simp only [cell161Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell161Parameters 11
    9842431 9854028 cell161CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell161Certificate : CellCertificate ⟨11, by decide⟩ ⟨161, by decide⟩ where
  parameters := cell161Parameters
  coeff := cell161Coeff
  data := cell161Rows
  rows := 146
  parameters_valid := cell161Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell161Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell161Coefficient_bound hm hQ i


def cell162CoefficientIntegers : Fin 11 → ℤ := ![-799310099, 106688299, 61775030, -198144019, 532095241, 45833333, 54166666, 31, -17, 86075116, 25065155]

theorem cell162Coefficient_decode (i : Fin 11) :
    signedAt cell162Coeff i = cell162CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell162Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell162Coeff i : ℝ)/10^8 ≤
      cell162Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9854028/10^7) (9865625/10^7) i := by
  simp only [cell162Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell162Parameters 11
    9854028 9865625 cell162CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell162Certificate : CellCertificate ⟨11, by decide⟩ ⟨162, by decide⟩ where
  parameters := cell162Parameters
  coeff := cell162Coeff
  data := cell162Rows
  rows := 144
  parameters_valid := cell162Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell162Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell162Coefficient_bound hm hQ i


def cell163CoefficientIntegers : Fin 11 → ℤ := ![-799279558, 106742899, 61775030, -198190618, 532598527, 45833333, 54166666, 32, -17, 86085193, 25085714]

theorem cell163Coefficient_decode (i : Fin 11) :
    signedAt cell163Coeff i = cell163CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell163Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell163Coeff i : ℝ)/10^8 ≤
      cell163Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9865625/10^7) (9877222/10^7) i := by
  simp only [cell163Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell163Parameters 11
    9865625 9877222 cell163CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell163Certificate : CellCertificate ⟨11, by decide⟩ ⟨163, by decide⟩ where
  parameters := cell163Parameters
  coeff := cell163Coeff
  data := cell163Rows
  rows := 142
  parameters_valid := cell163Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell163Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell163Coefficient_bound hm hQ i


def cell164CoefficientIntegers : Fin 11 → ℤ := ![-515300933, 226033299, 61775030, -475755030, 269671865, 45833333, 54166666, -1, -1, 0, 69112466]

theorem cell164Coefficient_decode (i : Fin 11) :
    signedAt cell164Coeff i = cell164CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell164Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell164Coeff i : ℝ)/10^8 ≤
      cell164Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9877222/10^7) (9888819/10^7) i := by
  simp only [cell164Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell164Parameters 11
    9877222 9888819 cell164CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell164Certificate : CellCertificate ⟨11, by decide⟩ ⟨164, by decide⟩ where
  parameters := cell164Parameters
  coeff := cell164Coeff
  data := cell164Rows
  rows := 53
  parameters_valid := cell164Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell164Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell164Coefficient_bound hm hQ i


def cell165CoefficientIntegers : Fin 11 → ℤ := ![-505445833, 226033299, 61775030, -485265746, 269988491, 45833333, 54166666, -1, -1, 0, 69112466]

theorem cell165Coefficient_decode (i : Fin 11) :
    signedAt cell165Coeff i = cell165CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell165Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell165Coeff i : ℝ)/10^8 ≤
      cell165Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9888819/10^7) (9900417/10^7) i := by
  simp only [cell165Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell165Parameters 11
    9888819 9900417 cell165CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell165Certificate : CellCertificate ⟨11, by decide⟩ ⟨165, by decide⟩ where
  parameters := cell165Parameters
  coeff := cell165Coeff
  data := cell165Rows
  rows := 42
  parameters_valid := cell165Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell165Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell165Coefficient_bound hm hQ i


def cell166CoefficientIntegers : Fin 11 → ℤ := ![-434578302, 226033299, 61775030, -555153462, 270305145, 45833333, 54166666, -1, -1, 0, 52357929]

theorem cell166Coefficient_decode (i : Fin 11) :
    signedAt cell166Coeff i = cell166CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell166Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell166Coeff i : ℝ)/10^8 ≤
      cell166Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9900417/10^7) (9912014/10^7) i := by
  simp only [cell166Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell166Parameters 11
    9900417 9912014 cell166CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell166Certificate : CellCertificate ⟨11, by decide⟩ ⟨166, by decide⟩ where
  parameters := cell166Parameters
  coeff := cell166Coeff
  data := cell166Rows
  rows := 29
  parameters_valid := cell166Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell166Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell166Coefficient_bound hm hQ i


def cell167CoefficientIntegers : Fin 11 → ℤ := ![-395198280, 226033299, 61775030, -594336274, 270621771, 45833333, 54166666, -1, -1, 0, 52357929]

theorem cell167Coefficient_decode (i : Fin 11) :
    signedAt cell167Coeff i = cell167CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell167Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell167Coeff i : ℝ)/10^8 ≤
      cell167Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9912014/10^7) (9923611/10^7) i := by
  simp only [cell167Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell167Parameters 11
    9912014 9923611 cell167CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell167Certificate : CellCertificate ⟨11, by decide⟩ ⟨167, by decide⟩ where
  parameters := cell167Parameters
  coeff := cell167Coeff
  data := cell167Rows
  rows := 25
  parameters_valid := cell167Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell167Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell167Coefficient_bound hm hQ i


def cell168CoefficientIntegers : Fin 11 → ℤ := ![-355108462, 226033299, 61775030, -634142886, 270938396, 45833333, 54166666, -1, -1, 0, 52357929]

theorem cell168Coefficient_decode (i : Fin 11) :
    signedAt cell168Coeff i = cell168CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell168Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell168Coeff i : ℝ)/10^8 ≤
      cell168Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9923611/10^7) (9935208/10^7) i := by
  simp only [cell168Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell168Parameters 11
    9923611 9935208 cell168CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell168Certificate : CellCertificate ⟨11, by decide⟩ ⟨168, by decide⟩ where
  parameters := cell168Parameters
  coeff := cell168Coeff
  data := cell168Rows
  rows := 23
  parameters_valid := cell168Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell168Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell168Coefficient_bound hm hQ i


def cell169CoefficientIntegers : Fin 11 → ℤ := ![-246906389, 226033299, 61775030, -741717503, 271255022, 45833333, 54166666, -1, -1, 0, 39792026]

theorem cell169Coefficient_decode (i : Fin 11) :
    signedAt cell169Coeff i = cell169CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell169Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell169Coeff i : ℝ)/10^8 ≤
      cell169Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9935208/10^7) (9946806/10^7) i := by
  simp only [cell169Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell169Parameters 11
    9935208 9946806 cell169CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell169Certificate : CellCertificate ⟨11, by decide⟩ ⟨169, by decide⟩ where
  parameters := cell169Parameters
  coeff := cell169Coeff
  data := cell169Rows
  rows := 17
  parameters_valid := cell169Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell169Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell169Coefficient_bound hm hQ i


def cell170CoefficientIntegers : Fin 11 → ℤ := ![-178541793, 226033299, 61775030, -809685619, 271571676, 45833333, 54166666, -1, -1, 0, 39792026]

theorem cell170Coefficient_decode (i : Fin 11) :
    signedAt cell170Coeff i = cell170CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell170Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell170Coeff i : ℝ)/10^8 ≤
      cell170Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9946806/10^7) (9958403/10^7) i := by
  simp only [cell170Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell170Parameters 11
    9946806 9958403 cell170CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell170Certificate : CellCertificate ⟨11, by decide⟩ ⟨170, by decide⟩ where
  parameters := cell170Parameters
  coeff := cell170Coeff
  data := cell170Rows
  rows := 16
  parameters_valid := cell170Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell170Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell170Coefficient_bound hm hQ i


def cell171CoefficientIntegers : Fin 11 → ℤ := ![-89309448, 226033299, 61775030, -898450531, 271888302, 45833333, 54166666, -1, -1, 0, 39792026]

theorem cell171Coefficient_decode (i : Fin 11) :
    signedAt cell171Coeff i = cell171CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell171Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell171Coeff i : ℝ)/10^8 ≤
      cell171Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9958403/10^7) (9970000/10^7) i := by
  simp only [cell171Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell171Parameters 11
    9958403 9970000 cell171CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell171Certificate : CellCertificate ⟨11, by decide⟩ ⟨171, by decide⟩ where
  parameters := cell171Parameters
  coeff := cell171Coeff
  data := cell171Rows
  rows := 15
  parameters_valid := cell171Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell171Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell171Coefficient_bound hm hQ i


def cell172CoefficientIntegers : Fin 11 → ℤ := ![116084766, 226033299, 61775030, -1103016318, 272204927, 45833333, 54166666, -1, -1, 0, 27226123]

theorem cell172Coefficient_decode (i : Fin 11) :
    signedAt cell172Coeff i = cell172CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell172Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell172Coeff i : ℝ)/10^8 ≤
      cell172Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (11/24) (9970000/10^7) (10000000/10^7) i := by
  simp only [cell172Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell172Parameters 11
    9970000 10000000 cell172CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell172Certificate : CellCertificate ⟨11, by decide⟩ ⟨172, by decide⟩ where
  parameters := cell172Parameters
  coeff := cell172Coeff
  data := cell172Rows
  rows := 12
  parameters_valid := cell172Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell172Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell172Coefficient_bound hm hQ i


noncomputable def certificates : (cell : Fin 173) → CellCertificate ⟨11, by decide⟩ cell :=
  (Fin.cases cell000Certificate (Fin.cases cell001Certificate (Fin.cases cell002Certificate (Fin.cases cell003Certificate (Fin.cases cell004Certificate (Fin.cases cell005Certificate (Fin.cases cell006Certificate (Fin.cases cell007Certificate (Fin.cases cell008Certificate (Fin.cases cell009Certificate (Fin.cases cell010Certificate (Fin.cases cell011Certificate (Fin.cases cell012Certificate (Fin.cases cell013Certificate (Fin.cases cell014Certificate (Fin.cases cell015Certificate (Fin.cases cell016Certificate (Fin.cases cell017Certificate (Fin.cases cell018Certificate (Fin.cases cell019Certificate (Fin.cases cell020Certificate (Fin.cases cell021Certificate (Fin.cases cell022Certificate (Fin.cases cell023Certificate (Fin.cases cell024Certificate (Fin.cases cell025Certificate (Fin.cases cell026Certificate (Fin.cases cell027Certificate (Fin.cases cell028Certificate (Fin.cases cell029Certificate (Fin.cases cell030Certificate (Fin.cases cell031Certificate (Fin.cases cell032Certificate (Fin.cases cell033Certificate (Fin.cases cell034Certificate (Fin.cases cell035Certificate (Fin.cases cell036Certificate (Fin.cases cell037Certificate (Fin.cases cell038Certificate (Fin.cases cell039Certificate (Fin.cases cell040Certificate (Fin.cases cell041Certificate (Fin.cases cell042Certificate (Fin.cases cell043Certificate (Fin.cases cell044Certificate (Fin.cases cell045Certificate (Fin.cases cell046Certificate (Fin.cases cell047Certificate (Fin.cases cell048Certificate (Fin.cases cell049Certificate (Fin.cases cell050Certificate (Fin.cases cell051Certificate (Fin.cases cell052Certificate (Fin.cases cell053Certificate (Fin.cases cell054Certificate (Fin.cases cell055Certificate (Fin.cases cell056Certificate (Fin.cases cell057Certificate (Fin.cases cell058Certificate (Fin.cases cell059Certificate (Fin.cases cell060Certificate (Fin.cases cell061Certificate (Fin.cases cell062Certificate (Fin.cases cell063Certificate (Fin.cases cell064Certificate (Fin.cases cell065Certificate (Fin.cases cell066Certificate (Fin.cases cell067Certificate (Fin.cases cell068Certificate (Fin.cases cell069Certificate (Fin.cases cell070Certificate (Fin.cases cell071Certificate (Fin.cases cell072Certificate (Fin.cases cell073Certificate (Fin.cases cell074Certificate (Fin.cases cell075Certificate (Fin.cases cell076Certificate (Fin.cases cell077Certificate (Fin.cases cell078Certificate (Fin.cases cell079Certificate (Fin.cases cell080Certificate (Fin.cases cell081Certificate (Fin.cases cell082Certificate (Fin.cases cell083Certificate (Fin.cases cell084Certificate (Fin.cases cell085Certificate (Fin.cases cell086Certificate (Fin.cases cell087Certificate (Fin.cases cell088Certificate (Fin.cases cell089Certificate (Fin.cases cell090Certificate (Fin.cases cell091Certificate (Fin.cases cell092Certificate (Fin.cases cell093Certificate (Fin.cases cell094Certificate (Fin.cases cell095Certificate (Fin.cases cell096Certificate (Fin.cases cell097Certificate (Fin.cases cell098Certificate (Fin.cases cell099Certificate (Fin.cases cell100Certificate (Fin.cases cell101Certificate (Fin.cases cell102Certificate (Fin.cases cell103Certificate (Fin.cases cell104Certificate (Fin.cases cell105Certificate (Fin.cases cell106Certificate (Fin.cases cell107Certificate (Fin.cases cell108Certificate (Fin.cases cell109Certificate (Fin.cases cell110Certificate (Fin.cases cell111Certificate (Fin.cases cell112Certificate (Fin.cases cell113Certificate (Fin.cases cell114Certificate (Fin.cases cell115Certificate (Fin.cases cell116Certificate (Fin.cases cell117Certificate (Fin.cases cell118Certificate (Fin.cases cell119Certificate (Fin.cases cell120Certificate (Fin.cases cell121Certificate (Fin.cases cell122Certificate (Fin.cases cell123Certificate (Fin.cases cell124Certificate (Fin.cases cell125Certificate (Fin.cases cell126Certificate (Fin.cases cell127Certificate (Fin.cases cell128Certificate (Fin.cases cell129Certificate (Fin.cases cell130Certificate (Fin.cases cell131Certificate (Fin.cases cell132Certificate (Fin.cases cell133Certificate (Fin.cases cell134Certificate (Fin.cases cell135Certificate (Fin.cases cell136Certificate (Fin.cases cell137Certificate (Fin.cases cell138Certificate (Fin.cases cell139Certificate (Fin.cases cell140Certificate (Fin.cases cell141Certificate (Fin.cases cell142Certificate (Fin.cases cell143Certificate (Fin.cases cell144Certificate (Fin.cases cell145Certificate (Fin.cases cell146Certificate (Fin.cases cell147Certificate (Fin.cases cell148Certificate (Fin.cases cell149Certificate (Fin.cases cell150Certificate (Fin.cases cell151Certificate (Fin.cases cell152Certificate (Fin.cases cell153Certificate (Fin.cases cell154Certificate (Fin.cases cell155Certificate (Fin.cases cell156Certificate (Fin.cases cell157Certificate (Fin.cases cell158Certificate (Fin.cases cell159Certificate (Fin.cases cell160Certificate (Fin.cases cell161Certificate (Fin.cases cell162Certificate (Fin.cases cell163Certificate (Fin.cases cell164Certificate (Fin.cases cell165Certificate (Fin.cases cell166Certificate (Fin.cases cell167Certificate (Fin.cases cell168Certificate (Fin.cases cell169Certificate (Fin.cases cell170Certificate (Fin.cases cell171Certificate (Fin.cases cell172Certificate (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Frankl.Certificate.Rank11
