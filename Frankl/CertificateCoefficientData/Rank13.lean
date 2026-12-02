import Frankl.CertificateRanks.Rank13
import Frankl.CertificateCatalogue
import Frankl.CertificateCoefficientData.Rank11

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.Certificate.Rank13

def cell000CoefficientIntegers : Fin 11 → ℤ := ![14060104, -581342501, -11938224970, 10278815660, 85178025, 54166666, 45833333, -1, -1, 40750753, 2177083]

theorem cell000Coefficient_decode (i : Fin 11) :
    signedAt cell000Coeff i = cell000CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell000Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell000Coeff i : ℝ)/10^8 ≤
      cell000Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (1281250/10^7) (1531920/10^7) i := by
  simp only [cell000Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell000Parameters 13
    1281250 1531920 cell000CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell000Certificate : CellCertificate ⟨13, by decide⟩ ⟨0, by decide⟩ where
  parameters := cell000Parameters
  coeff := cell000Coeff
  data := cell000Rows
  rows := 41
  parameters_valid := cell000Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell000Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell000Coefficient_bound hm hQ i


def cell001CoefficientIntegers : Fin 11 → ℤ := ![-792232127, -206001, -22992970, -21090522, 101842669, 54166666, 45833333, -1, -1, 42345270, 2177083]

theorem cell001Coefficient_decode (i : Fin 11) :
    signedAt cell001Coeff i = cell001CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell001Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell001Coeff i : ℝ)/10^8 ≤
      cell001Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (1531920/10^7) (1782589/10^7) i := by
  simp only [cell001Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell001Parameters 13
    1531920 1782589 cell001CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell001Certificate : CellCertificate ⟨13, by decide⟩ ⟨1, by decide⟩ where
  parameters := cell001Parameters
  coeff := cell001Coeff
  data := cell001Rows
  rows := 28
  parameters_valid := cell001Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell001Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell001Coefficient_bound hm hQ i


def cell002CoefficientIntegers : Fin 11 → ℤ := ![-792899643, -5701, -23809670, -22867805, 118507247, 54166666, 45833333, -1, -1, 43939659, 2177083]

theorem cell002Coefficient_decode (i : Fin 11) :
    signedAt cell002Coeff i = cell002CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell002Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell002Coeff i : ℝ)/10^8 ≤
      cell002Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (1782589/10^7) (2033259/10^7) i := by
  simp only [cell002Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell002Parameters 13
    1782589 2033259 cell002CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell002Certificate : CellCertificate ⟨13, by decide⟩ ⟨2, by decide⟩ where
  parameters := cell002Parameters
  coeff := cell002Coeff
  data := cell002Rows
  rows := 38
  parameters_valid := cell002Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell002Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell002Coefficient_bound hm hQ i


def cell003CoefficientIntegers : Fin 11 → ℤ := ![-795122820, 3459099, 27216530, -24218323, 70253652, 54166666, 45833333, 6, -17, 2540779, 42774795]

theorem cell003Coefficient_decode (i : Fin 11) :
    signedAt cell003Coeff i = cell003CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell003Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell003Coeff i : ℝ)/10^8 ≤
      cell003Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (2033259/10^7) (2283929/10^7) i := by
  simp only [cell003Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell003Parameters 13
    2033259 2283929 cell003CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell003Certificate : CellCertificate ⟨13, by decide⟩ ⟨3, by decide⟩ where
  parameters := cell003Parameters
  coeff := cell003Coeff
  data := cell003Rows
  rows := 26
  parameters_valid := cell003Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell003Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell003Coefficient_bound hm hQ i


def cell004CoefficientIntegers : Fin 11 → ℤ := ![-795199892, 3898299, 31040530, -25664061, 65000984, 54166666, 45833333, 858614, -1879688, 0, 50389895]

theorem cell004Coefficient_decode (i : Fin 11) :
    signedAt cell004Coeff i = cell004CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell004Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell004Coeff i : ℝ)/10^8 ≤
      cell004Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (2283929/10^7) (2534598/10^7) i := by
  simp only [cell004Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell004Parameters 13
    2283929 2534598 cell004CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell004Certificate : CellCertificate ⟨13, by decide⟩ ⟨4, by decide⟩ where
  parameters := cell004Parameters
  coeff := cell004Coeff
  data := cell004Rows
  rows := 28
  parameters_valid := cell004Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell004Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell004Coefficient_bound hm hQ i


def cell005CoefficientIntegers : Fin 11 → ℤ := ![-795165543, 4115199, 32014130, -23581343, 143722934, 54166666, 45833333, 24198219, -47735814, 0, 19911616]

theorem cell005Coefficient_decode (i : Fin 11) :
    signedAt cell005Coeff i = cell005CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell005Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell005Coeff i : ℝ)/10^8 ≤
      cell005Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (2534598/10^7) (2785268/10^7) i := by
  simp only [cell005Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell005Parameters 13
    2534598 2785268 cell005CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell005Certificate : CellCertificate ⟨13, by decide⟩ ⟨5, by decide⟩ where
  parameters := cell005Parameters
  coeff := cell005Coeff
  data := cell005Rows
  rows := 25
  parameters_valid := cell005Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell005Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell005Coefficient_bound hm hQ i


def cell006CoefficientIntegers : Fin 11 → ℤ := ![-794992420, 4243499, 32622530, -26529731, 138880091, 54166666, 45833333, 20403407, -36627370, 0, 31200999]

theorem cell006Coefficient_decode (i : Fin 11) :
    signedAt cell006Coeff i = cell006CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell006Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell006Coeff i : ℝ)/10^8 ≤
      cell006Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (2785268/10^7) (3035938/10^7) i := by
  simp only [cell006Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell006Parameters 13
    2785268 3035938 cell006CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell006Certificate : CellCertificate ⟨13, by decide⟩ ⟨6, by decide⟩ where
  parameters := cell006Parameters
  coeff := cell006Coeff
  data := cell006Rows
  rows := 29
  parameters_valid := cell006Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell006Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell006Coefficient_bound hm hQ i


def cell007CoefficientIntegers : Fin 11 → ℤ := ![-794809140, 4718499, 34801630, -28045314, 167782904, 54166666, 45833333, 27566182, -45399778, 0, 22285702]

theorem cell007Coefficient_decode (i : Fin 11) :
    signedAt cell007Coeff i = cell007CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell007Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell007Coeff i : ℝ)/10^8 ≤
      cell007Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (3035938/10^7) (3286607/10^7) i := by
  simp only [cell007Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell007Parameters 13
    3035938 3286607 cell007CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell007Certificate : CellCertificate ⟨13, by decide⟩ ⟨7, by decide⟩ where
  parameters := cell007Parameters
  coeff := cell007Coeff
  data := cell007Rows
  rows := 29
  parameters_valid := cell007Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell007Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell007Coefficient_bound hm hQ i


def cell008CoefficientIntegers : Fin 11 → ℤ := ![-794672745, 5641799, 37978430, -30248196, 206757422, 54166666, 45833333, 37999358, -57809405, 0, 9673944]

theorem cell008Coefficient_decode (i : Fin 11) :
    signedAt cell008Coeff i = cell008CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell008Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell008Coeff i : ℝ)/10^8 ≤
      cell008Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (3286607/10^7) (3537277/10^7) i := by
  simp only [cell008Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell008Parameters 13
    3286607 3537277 cell008CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell008Certificate : CellCertificate ⟨13, by decide⟩ ⟨8, by decide⟩ where
  parameters := cell008Parameters
  coeff := cell008Coeff
  data := cell008Rows
  rows := 28
  parameters_valid := cell008Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell008Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell008Coefficient_bound hm hQ i


def cell009CoefficientIntegers : Fin 11 → ℤ := ![-794493055, 5286799, 36929030, -29035679, 235159625, 54166666, 45833333, 44999579, -63607656, 0, 3046541]

theorem cell009Coefficient_decode (i : Fin 11) :
    signedAt cell009Coeff i = cell009CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell009Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell009Coeff i : ℝ)/10^8 ≤
      cell009Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (3537277/10^7) (3787946/10^7) i := by
  simp only [cell009Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell009Parameters 13
    3537277 3787946 cell009CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell009Certificate : CellCertificate ⟨13, by decide⟩ ⟨9, by decide⟩ where
  parameters := cell009Parameters
  coeff := cell009Coeff
  data := cell009Rows
  rows := 27
  parameters_valid := cell009Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell009Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell009Coefficient_bound hm hQ i


def cell010CoefficientIntegers : Fin 11 → ℤ := ![-794798778, 5487599, 38993330, -29940262, 251824203, 54166666, 45833333, 48188472, -63607656, 0, 3781249]

theorem cell010Coefficient_decode (i : Fin 11) :
    signedAt cell010Coeff i = cell010CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell010Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell010Coeff i : ℝ)/10^8 ≤
      cell010Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (3787946/10^7) (4038616/10^7) i := by
  simp only [cell010Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell010Parameters 13
    3787946 4038616 cell010CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell010Certificate : CellCertificate ⟨13, by decide⟩ ⟨10, by decide⟩ where
  parameters := cell010Parameters
  coeff := cell010Coeff
  data := cell010Rows
  rows := 27
  parameters_valid := cell010Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell010Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell010Coefficient_bound hm hQ i


def cell011CoefficientIntegers : Fin 11 → ℤ := ![-794815767, 5248599, 39700730, -30090749, 268488847, 54166666, 45833333, 51377379, -63607656, 0, 2864583]

theorem cell011Coefficient_decode (i : Fin 11) :
    signedAt cell011Coeff i = cell011CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell011Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell011Coeff i : ℝ)/10^8 ≤
      cell011Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (4038616/10^7) (4289286/10^7) i := by
  simp only [cell011Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell011Parameters 13
    4038616 4289286 cell011CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell011Certificate : CellCertificate ⟨13, by decide⟩ ⟨11, by decide⟩ where
  parameters := cell011Parameters
  coeff := cell011Coeff
  data := cell011Rows
  rows := 26
  parameters_valid := cell011Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell011Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell011Coefficient_bound hm hQ i


def cell012CoefficientIntegers : Fin 11 → ℤ := ![-794856127, 5275099, 43320030, -31892532, 285153491, 54166666, 45833333, 54566285, -63607656, 0, 2864583]

theorem cell012Coefficient_decode (i : Fin 11) :
    signedAt cell012Coeff i = cell012CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell012Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell012Coeff i : ℝ)/10^8 ≤
      cell012Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (4289286/10^7) (4539955/10^7) i := by
  simp only [cell012Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell012Parameters 13
    4289286 4539955 cell012CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell012Certificate : CellCertificate ⟨13, by decide⟩ ⟨12, by decide⟩ where
  parameters := cell012Parameters
  coeff := cell012Coeff
  data := cell012Rows
  rows := 25
  parameters_valid := cell012Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell012Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell012Coefficient_bound hm hQ i


def cell013CoefficientIntegers : Fin 11 → ℤ := ![-794836995, 6904499, 57062530, -41359615, 243564136, 54166666, 45833333, 38839485, -42775188, 0, 24953043]

theorem cell013Coefficient_decode (i : Fin 11) :
    signedAt cell013Coeff i = cell013CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell013Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell013Coeff i : ℝ)/10^8 ≤
      cell013Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (4539955/10^7) (4790625/10^7) i := by
  simp only [cell013Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell013Parameters 13
    4539955 4790625 cell013CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell013Certificate : CellCertificate ⟨13, by decide⟩ ⟨13, by decide⟩ where
  parameters := cell013Parameters
  coeff := cell013Coeff
  data := cell013Rows
  rows := 27
  parameters_valid := cell013Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell013Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell013Coefficient_bound hm hQ i


def cell014CoefficientIntegers : Fin 11 → ℤ := ![-794657950, 7252399, 61775030, -43581902, 266140010, 54166666, 45833333, 43947832, -45868580, 0, 21809265]

theorem cell014Coefficient_decode (i : Fin 11) :
    signedAt cell014Coeff i = cell014CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell014Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell014Coeff i : ℝ)/10^8 ≤
      cell014Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (4790625/10^7) (5041295/10^7) i := by
  simp only [cell014Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell014Parameters 13
    4790625 5041295 cell014CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell014Certificate : CellCertificate ⟨13, by decide⟩ ⟨14, by decide⟩ where
  parameters := cell014Parameters
  coeff := cell014Coeff
  data := cell014Rows
  rows := 26
  parameters_valid := cell014Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell014Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell014Coefficient_bound hm hQ i


def cell015CoefficientIntegers : Fin 11 → ℤ := ![-794548686, 7117199, 61775030, -45482085, 211640269, 54166666, 45833333, 24028879, -23832051, 0, 44204731]

theorem cell015Coefficient_decode (i : Fin 11) :
    signedAt cell015Coeff i = cell015CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell015Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell015Coeff i : ℝ)/10^8 ≤
      cell015Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (5041295/10^7) (5291964/10^7) i := by
  simp only [cell015Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell015Parameters 13
    5041295 5291964 cell015CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell015Certificate : CellCertificate ⟨13, by decide⟩ ⟨15, by decide⟩ where
  parameters := cell015Parameters
  coeff := cell015Coeff
  data := cell015Rows
  rows := 29
  parameters_valid := cell015Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell015Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell015Coefficient_bound hm hQ i


def cell016CoefficientIntegers : Fin 11 → ℤ := ![-794498400, 6717899, 61775030, -45135668, 226853002, 54166666, 45833333, 26746343, -25270716, 0, 42742633]

theorem cell016Coefficient_decode (i : Fin 11) :
    signedAt cell016Coeff i = cell016CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell016Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell016Coeff i : ℝ)/10^8 ≤
      cell016Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (5291964/10^7) (5542634/10^7) i := by
  simp only [cell016Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell016Parameters 13
    5291964 5542634 cell016CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell016Certificate : CellCertificate ⟨13, by decide⟩ ⟨16, by decide⟩ where
  parameters := cell016Parameters
  coeff := cell016Coeff
  data := cell016Rows
  rows := 29
  parameters_valid := cell016Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell016Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell016Coefficient_bound hm hQ i


def cell017CoefficientIntegers : Fin 11 → ℤ := ![-794518437, 6333399, 61775030, -44787655, 243551042, 54166666, 45833333, 29946093, -27014317, 0, 40970632]

theorem cell017Coefficient_decode (i : Fin 11) :
    signedAt cell017Coeff i = cell017CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell017Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell017Coeff i : ℝ)/10^8 ≤
      cell017Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (5542634/10^7) (5793304/10^7) i := by
  simp only [cell017Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell017Parameters 13
    5542634 5793304 cell017CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell017Certificate : CellCertificate ⟨13, by decide⟩ ⟨17, by decide⟩ where
  parameters := cell017Parameters
  coeff := cell017Coeff
  data := cell017Rows
  rows := 28
  parameters_valid := cell017Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell017Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell017Coefficient_bound hm hQ i


def cell018CoefficientIntegers : Fin 11 → ℤ := ![-794619134, 6876099, 61775030, -49075062, 286879721, 54166666, 45833333, 38176914, -32949173, 4187969, 31767262]

theorem cell018Coefficient_decode (i : Fin 11) :
    signedAt cell018Coeff i = cell018CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell018Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell018Coeff i : ℝ)/10^8 ≤
      cell018Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (5793304/10^7) (6043973/10^7) i := by
  simp only [cell018Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell018Parameters 13
    5793304 6043973 cell018CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell018Certificate : CellCertificate ⟨13, by decide⟩ ⟨18, by decide⟩ where
  parameters := cell018Parameters
  coeff := cell018Coeff
  data := cell018Rows
  rows := 30
  parameters_valid := cell018Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell018Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell018Coefficient_bound hm hQ i


def cell019CoefficientIntegers : Fin 11 → ℤ := ![-794740644, 9114799, 61775030, -59240264, 325810760, 54166666, 45833333, 40624515, -33607460, 13103552, 18581695]

theorem cell019Coefficient_decode (i : Fin 11) :
    signedAt cell019Coeff i = cell019CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell019Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell019Coeff i : ℝ)/10^8 ≤
      cell019Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (6043973/10^7) (6294643/10^7) i := by
  simp only [cell019Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell019Parameters 13
    6043973 6294643 cell019CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell019Certificate : CellCertificate ⟨13, by decide⟩ ⟨19, by decide⟩ where
  parameters := cell019Parameters
  coeff := cell019Coeff
  data := cell019Rows
  rows := 33
  parameters_valid := cell019Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell019Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell019Coefficient_bound hm hQ i


def cell020CoefficientIntegers : Fin 11 → ℤ := ![-794904101, 8424499, 61775030, -61314252, 418470447, 54166666, 45833333, 65222039, -51807577, 16425686, 2864583]

theorem cell020Coefficient_decode (i : Fin 11) :
    signedAt cell020Coeff i = cell020CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell020Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell020Coeff i : ℝ)/10^8 ≤
      cell020Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (6294643/10^7) (6545312/10^7) i := by
  simp only [cell020Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell020Parameters 13
    6294643 6545312 cell020CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell020Certificate : CellCertificate ⟨13, by decide⟩ ⟨20, by decide⟩ where
  parameters := cell020Parameters
  coeff := cell020Coeff
  data := cell020Rows
  rows := 31
  parameters_valid := cell020Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell020Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell020Coefficient_bound hm hQ i


def cell021CoefficientIntegers : Fin 11 → ℤ := ![-795158803, 7848199, 61775030, -60745551, 435135025, 54166666, 45833333, 68260569, -52144627, 16243845, 2864583]

theorem cell021Coefficient_decode (i : Fin 11) :
    signedAt cell021Coeff i = cell021CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell021Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell021Coeff i : ℝ)/10^8 ≤
      cell021Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (6545312/10^7) (6795982/10^7) i := by
  simp only [cell021Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell021Parameters 13
    6545312 6795982 cell021CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell021Certificate : CellCertificate ⟨13, by decide⟩ ⟨21, by decide⟩ where
  parameters := cell021Parameters
  coeff := cell021Coeff
  data := cell021Rows
  rows := 32
  parameters_valid := cell021Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell021Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell021Coefficient_bound hm hQ i


def cell022CoefficientIntegers : Fin 11 → ℤ := ![-795490823, 8910599, 61775030, -67859739, 451799669, 54166666, 45833333, 65378441, -48100806, 22362924, 2177083]

theorem cell022Coefficient_decode (i : Fin 11) :
    signedAt cell022Coeff i = cell022CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell022Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell022Coeff i : ℝ)/10^8 ≤
      cell022Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (6795982/10^7) (7046652/10^7) i := by
  simp only [cell022Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell022Parameters 13
    6795982 7046652 cell022CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell022Certificate : CellCertificate ⟨13, by decide⟩ ⟨22, by decide⟩ where
  parameters := cell022Parameters
  coeff := cell022Coeff
  data := cell022Rows
  rows := 37
  parameters_valid := cell022Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell022Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell022Coefficient_bound hm hQ i


def cell023CoefficientIntegers : Fin 11 → ℤ := ![-795883384, 8062599, 61775030, -65739391, 468464314, 54166666, 45833333, 69587798, -49376498, 20879926, 2177083]

theorem cell023Coefficient_decode (i : Fin 11) :
    signedAt cell023Coeff i = cell023CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell023Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell023Coeff i : ℝ)/10^8 ≤
      cell023Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (7046652/10^7) (7297321/10^7) i := by
  simp only [cell023Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell023Parameters 13
    7046652 7297321 cell023CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell023Certificate : CellCertificate ⟨13, by decide⟩ ⟨23, by decide⟩ where
  parameters := cell023Parameters
  coeff := cell023Coeff
  data := cell023Rows
  rows := 39
  parameters_valid := cell023Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell023Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell023Coefficient_bound hm hQ i


def cell024CoefficientIntegers : Fin 11 → ℤ := ![-796399375, 10421699, 61775030, -79588042, 485128891, 54166666, 45833333, 62937662, -43123814, 32774147, 1490958]

theorem cell024Coefficient_decode (i : Fin 11) :
    signedAt cell024Coeff i = cell024CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell024Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell024Coeff i : ℝ)/10^8 ≤
      cell024Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (7297321/10^7) (7547991/10^7) i := by
  simp only [cell024Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell024Parameters 13
    7297321 7547991 cell024CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell024Certificate : CellCertificate ⟨13, by decide⟩ ⟨24, by decide⟩ where
  parameters := cell024Parameters
  coeff := cell024Coeff
  data := cell024Rows
  rows := 44
  parameters_valid := cell024Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell024Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell024Coefficient_bound hm hQ i


def cell025CoefficientIntegers : Fin 11 → ℤ := ![-796866594, 13426899, 61775030, -96795459, 501793536, 54166666, 45833333, 51639839, -34207672, 47549534, 1489583]

theorem cell025Coefficient_decode (i : Fin 11) :
    signedAt cell025Coeff i = cell025CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell025Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell025Coeff i : ℝ)/10^8 ≤
      cell025Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (7547991/10^7) (7798661/10^7) i := by
  simp only [cell025Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell025Parameters 13
    7547991 7798661 cell025CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell025Certificate : CellCertificate ⟨13, by decide⟩ ⟨25, by decide⟩ where
  parameters := cell025Parameters
  coeff := cell025Coeff
  data := cell025Rows
  rows := 52
  parameters_valid := cell025Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell025Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell025Coefficient_bound hm hQ i


def cell026CoefficientIntegers : Fin 11 → ℤ := ![-797298206, 18133399, 61775030, -122517189, 518458180, 54166666, 45833333, 33141646, -21248293, 69571017, 1489583]

theorem cell026Coefficient_decode (i : Fin 11) :
    signedAt cell026Coeff i = cell026CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell026Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell026Coeff i : ℝ)/10^8 ≤
      cell026Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (7798661/10^7) (8049330/10^7) i := by
  simp only [cell026Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell026Parameters 13
    7798661 8049330 cell026CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell026Certificate : CellCertificate ⟨13, by decide⟩ ⟨26, by decide⟩ where
  parameters := cell026Parameters
  coeff := cell026Coeff
  data := cell026Rows
  rows := 66
  parameters_valid := cell026Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell026Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell026Coefficient_bound hm hQ i


def cell027CoefficientIntegers : Fin 11 → ℤ := ![-797760957, 17996699, 61775030, -123827309, 535122758, 54166666, 45833333, 33867984, -21037767, 70983842, 802083]

theorem cell027Coefficient_decode (i : Fin 11) :
    signedAt cell027Coeff i = cell027CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell027Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell027Coeff i : ℝ)/10^8 ≤
      cell027Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8049330/10^7) (8300000/10^7) i := by
  simp only [cell027Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell027Parameters 13
    8049330 8300000 cell027CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell027Certificate : CellCertificate ⟨13, by decide⟩ ⟨27, by decide⟩ where
  parameters := cell027Parameters
  coeff := cell027Coeff
  data := cell027Rows
  rows := 70
  parameters_valid := cell027Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell027Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell027Coefficient_bound hm hQ i


def cell028CoefficientIntegers : Fin 11 → ℤ := ![-797775785, 17568499, 61775030, -124024352, 551787402, 54166666, 45833333, 34980825, -21072787, 71483250, 802083]

theorem cell028Coefficient_decode (i : Fin 11) :
    signedAt cell028Coeff i = cell028CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell028Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell028Coeff i : ℝ)/10^8 ≤
      cell028Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8300000/10^7) (8311597/10^7) i := by
  simp only [cell028Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell028Parameters 13
    8300000 8311597 cell028CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell028Certificate : CellCertificate ⟨13, by decide⟩ ⟨28, by decide⟩ where
  parameters := cell028Parameters
  coeff := cell028Coeff
  data := cell028Rows
  rows := 70
  parameters_valid := cell028Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell028Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell028Coefficient_bound hm hQ i


def cell029CoefficientIntegers : Fin 11 → ℤ := ![-797799385, 17548699, 61775030, -124033465, 552558376, 54166666, 45833333, 35055637, -21088389, 71506351, 802083]

theorem cell029Coefficient_decode (i : Fin 11) :
    signedAt cell029Coeff i = cell029CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell029Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell029Coeff i : ℝ)/10^8 ≤
      cell029Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8311597/10^7) (8323194/10^7) i := by
  simp only [cell029Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell029Parameters 13
    8311597 8323194 cell029CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell029Certificate : CellCertificate ⟨13, by decide⟩ ⟨29, by decide⟩ where
  parameters := cell029Parameters
  coeff := cell029Coeff
  data := cell029Rows
  rows := 70
  parameters_valid := cell029Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell029Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell029Coefficient_bound hm hQ i


def cell030CoefficientIntegers : Fin 11 → ℤ := ![-797823191, 17528899, 61775030, -124042569, 553329349, 54166666, 45833333, 35130468, -21103959, 71529471, 802083]

theorem cell030Coefficient_decode (i : Fin 11) :
    signedAt cell030Coeff i = cell030CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell030Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell030Coeff i : ℝ)/10^8 ≤
      cell030Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8323194/10^7) (8334792/10^7) i := by
  simp only [cell030Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell030Parameters 13
    8323194 8334792 cell030CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell030Certificate : CellCertificate ⟨13, by decide⟩ ⟨30, by decide⟩ where
  parameters := cell030Parameters
  coeff := cell030Coeff
  data := cell030Rows
  rows := 70
  parameters_valid := cell030Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell030Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell030Coefficient_bound hm hQ i


def cell031CoefficientIntegers : Fin 11 → ℤ := ![-797847123, 17509099, 61775030, -124051727, 554100389, 54166666, 45833333, 35205348, -21119513, 71552582, 802083]

theorem cell031Coefficient_decode (i : Fin 11) :
    signedAt cell031Coeff i = cell031CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell031Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell031Coeff i : ℝ)/10^8 ≤
      cell031Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8334792/10^7) (8346389/10^7) i := by
  simp only [cell031Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell031Parameters 13
    8334792 8346389 cell031CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell031Certificate : CellCertificate ⟨13, by decide⟩ ⟨31, by decide⟩ where
  parameters := cell031Parameters
  coeff := cell031Coeff
  data := cell031Rows
  rows := 70
  parameters_valid := cell031Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell031Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell031Coefficient_bound hm hQ i


def cell032CoefficientIntegers : Fin 11 → ℤ := ![-797871201, 17489299, 61775030, -124060859, 554871362, 54166666, 45833333, 35280242, -21135034, 71575626, 802083]

theorem cell032Coefficient_decode (i : Fin 11) :
    signedAt cell032Coeff i = cell032CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell032Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell032Coeff i : ℝ)/10^8 ≤
      cell032Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8346389/10^7) (8357986/10^7) i := by
  simp only [cell032Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell032Parameters 13
    8346389 8357986 cell032CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell032Certificate : CellCertificate ⟨13, by decide⟩ ⟨32, by decide⟩ where
  parameters := cell032Parameters
  coeff := cell032Coeff
  data := cell032Rows
  rows := 70
  parameters_valid := cell032Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell032Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell032Coefficient_bound hm hQ i


def cell033CoefficientIntegers : Fin 11 → ℤ := ![-797895499, 17469399, 61775030, -124069946, 555642336, 54166666, 45833333, 35355180, -21150539, 71598747, 802083]

theorem cell033Coefficient_decode (i : Fin 11) :
    signedAt cell033Coeff i = cell033CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell033Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell033Coeff i : ℝ)/10^8 ≤
      cell033Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8357986/10^7) (8369583/10^7) i := by
  simp only [cell033Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell033Parameters 13
    8357986 8369583 cell033CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell033Certificate : CellCertificate ⟨13, by decide⟩ ⟨33, by decide⟩ where
  parameters := cell033Parameters
  coeff := cell033Coeff
  data := cell033Rows
  rows := 70
  parameters_valid := cell033Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell033Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell033Coefficient_bound hm hQ i


def cell034CoefficientIntegers : Fin 11 → ℤ := ![-797919982, 17449599, 61775030, -124079097, 556413309, 54166666, 45833333, 35430164, -21166028, 71621860, 802083]

theorem cell034Coefficient_decode (i : Fin 11) :
    signedAt cell034Coeff i = cell034CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell034Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell034Coeff i : ℝ)/10^8 ≤
      cell034Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8369583/10^7) (8381181/10^7) i := by
  simp only [cell034Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell034Parameters 13
    8369583 8381181 cell034CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell034Certificate : CellCertificate ⟨13, by decide⟩ ⟨34, by decide⟩ where
  parameters := cell034Parameters
  coeff := cell034Coeff
  data := cell034Rows
  rows := 70
  parameters_valid := cell034Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell034Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell034Coefficient_bound hm hQ i


def cell035CoefficientIntegers : Fin 11 → ℤ := ![-797944672, 17429799, 61775030, -124088203, 557184349, 54166666, 45833333, 35505196, -21181500, 71644964, 802083]

theorem cell035Coefficient_decode (i : Fin 11) :
    signedAt cell035Coeff i = cell035CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell035Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell035Coeff i : ℝ)/10^8 ≤
      cell035Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8381181/10^7) (8392778/10^7) i := by
  simp only [cell035Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell035Parameters 13
    8381181 8392778 cell035CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell035Certificate : CellCertificate ⟨13, by decide⟩ ⟨35, by decide⟩ where
  parameters := cell035Parameters
  coeff := cell035Coeff
  data := cell035Rows
  rows := 70
  parameters_valid := cell035Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell035Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell035Coefficient_bound hm hQ i


def cell036CoefficientIntegers : Fin 11 → ℤ := ![-797969581, 17409999, 61775030, -124097283, 557955322, 54166666, 45833333, 35580241, -21196940, 71668087, 802083]

theorem cell036Coefficient_decode (i : Fin 11) :
    signedAt cell036Coeff i = cell036CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell036Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell036Coeff i : ℝ)/10^8 ≤
      cell036Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8392778/10^7) (8404375/10^7) i := by
  simp only [cell036Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell036Parameters 13
    8392778 8404375 cell036CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell036Certificate : CellCertificate ⟨13, by decide⟩ ⟨36, by decide⟩ where
  parameters := cell036Parameters
  coeff := cell036Coeff
  data := cell036Rows
  rows := 70
  parameters_valid := cell036Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell036Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell036Coefficient_bound hm hQ i


def cell037CoefficientIntegers : Fin 11 → ℤ := ![-797994617, 17390199, 61775030, -124106419, 558726295, 54166666, 45833333, 35655331, -21212364, 71691201, 802083]

theorem cell037Coefficient_decode (i : Fin 11) :
    signedAt cell037Coeff i = cell037CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell037Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell037Coeff i : ℝ)/10^8 ≤
      cell037Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8404375/10^7) (8415972/10^7) i := by
  simp only [cell037Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell037Parameters 13
    8404375 8415972 cell037CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell037Certificate : CellCertificate ⟨13, by decide⟩ ⟨37, by decide⟩ where
  parameters := cell037Parameters
  coeff := cell037Coeff
  data := cell037Rows
  rows := 71
  parameters_valid := cell037Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell037Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell037Coefficient_bound hm hQ i


def cell038CoefficientIntegers : Fin 11 → ℤ := ![-798019863, 17370399, 61775030, -124115511, 559497269, 54166666, 45833333, 35730465, -21227772, 71714308, 802083]

theorem cell038Coefficient_decode (i : Fin 11) :
    signedAt cell038Coeff i = cell038CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell038Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell038Coeff i : ℝ)/10^8 ≤
      cell038Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8415972/10^7) (8427569/10^7) i := by
  simp only [cell038Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell038Parameters 13
    8415972 8427569 cell038CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell038Certificate : CellCertificate ⟨13, by decide⟩ ⟨38, by decide⟩ where
  parameters := cell038Parameters
  coeff := cell038Coeff
  data := cell038Rows
  rows := 71
  parameters_valid := cell038Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell038Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell038Coefficient_bound hm hQ i


def cell039CoefficientIntegers : Fin 11 → ℤ := ![-798045158, 17350599, 61775030, -124124695, 560268242, 54166666, 45833333, 35805615, -21243147, 71737348, 802083]

theorem cell039Coefficient_decode (i : Fin 11) :
    signedAt cell039Coeff i = cell039CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell039Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell039Coeff i : ℝ)/10^8 ≤
      cell039Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8427569/10^7) (8439167/10^7) i := by
  simp only [cell039Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell039Parameters 13
    8427569 8439167 cell039CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell039Certificate : CellCertificate ⟨13, by decide⟩ ⟨39, by decide⟩ where
  parameters := cell039Parameters
  coeff := cell039Coeff
  data := cell039Rows
  rows := 71
  parameters_valid := cell039Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell039Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell039Coefficient_bound hm hQ i


def cell040CoefficientIntegers : Fin 11 → ℤ := ![-798070818, 17330799, 61775030, -124133735, 561039282, 54166666, 45833333, 35880814, -21258505, 71760466, 802083]

theorem cell040Coefficient_decode (i : Fin 11) :
    signedAt cell040Coeff i = cell040CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell040Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell040Coeff i : ℝ)/10^8 ≤
      cell040Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8439167/10^7) (8450764/10^7) i := by
  simp only [cell040Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell040Parameters 13
    8439167 8450764 cell040CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell040Certificate : CellCertificate ⟨13, by decide⟩ ⟨40, by decide⟩ where
  parameters := cell040Parameters
  coeff := cell040Coeff
  data := cell040Rows
  rows := 71
  parameters_valid := cell040Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell040Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell040Coefficient_bound hm hQ i


def cell041CoefficientIntegers : Fin 11 → ℤ := ![-798096527, 17310999, 61775030, -124142922, 561810255, 54166666, 45833333, 35956052, -21273848, 71783575, 802083]

theorem cell041Coefficient_decode (i : Fin 11) :
    signedAt cell041Coeff i = cell041CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell041Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell041Coeff i : ℝ)/10^8 ≤
      cell041Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8450764/10^7) (8462361/10^7) i := by
  simp only [cell041Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell041Parameters 13
    8450764 8462361 cell041CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell041Certificate : CellCertificate ⟨13, by decide⟩ ⟨41, by decide⟩ where
  parameters := cell041Parameters
  coeff := cell041Coeff
  data := cell041Rows
  rows := 73
  parameters_valid := cell041Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell041Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell041Coefficient_bound hm hQ i


def cell042CoefficientIntegers : Fin 11 → ℤ := ![-798122530, 17291199, 61775030, -124151966, 562581228, 54166666, 45833333, 36031334, -21289174, 71806676, 802083]

theorem cell042Coefficient_decode (i : Fin 11) :
    signedAt cell042Coeff i = cell042CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell042Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell042Coeff i : ℝ)/10^8 ≤
      cell042Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8462361/10^7) (8473958/10^7) i := by
  simp only [cell042Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell042Parameters 13
    8462361 8473958 cell042CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell042Certificate : CellCertificate ⟨13, by decide⟩ ⟨42, by decide⟩ where
  parameters := cell042Parameters
  coeff := cell042Coeff
  data := cell042Rows
  rows := 73
  parameters_valid := cell042Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell042Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell042Coefficient_bound hm hQ i


def cell043CoefficientIntegers : Fin 11 → ℤ := ![-798148593, 17271299, 61775030, -124161102, 563352202, 54166666, 45833333, 36106633, -21304468, 71829797, 802083]

theorem cell043Coefficient_decode (i : Fin 11) :
    signedAt cell043Coeff i = cell043CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell043Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell043Coeff i : ℝ)/10^8 ≤
      cell043Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8473958/10^7) (8485556/10^7) i := by
  simp only [cell043Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell043Parameters 13
    8473958 8485556 cell043CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell043Certificate : CellCertificate ⟨13, by decide⟩ ⟨43, by decide⟩ where
  parameters := cell043Parameters
  coeff := cell043Coeff
  data := cell043Rows
  rows := 75
  parameters_valid := cell043Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell043Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell043Coefficient_bound hm hQ i


def cell044CoefficientIntegers : Fin 11 → ℤ := ![-798174925, 17251499, 61775030, -124170195, 564123241, 54166666, 45833333, 36181978, -21319746, 71852910, 802083]

theorem cell044Coefficient_decode (i : Fin 11) :
    signedAt cell044Coeff i = cell044CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell044Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell044Coeff i : ℝ)/10^8 ≤
      cell044Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8485556/10^7) (8497153/10^7) i := by
  simp only [cell044Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell044Parameters 13
    8485556 8497153 cell044CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell044Certificate : CellCertificate ⟨13, by decide⟩ ⟨44, by decide⟩ where
  parameters := cell044Parameters
  coeff := cell044Coeff
  data := cell044Rows
  rows := 75
  parameters_valid := cell044Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell044Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell044Coefficient_bound hm hQ i


def cell045CoefficientIntegers : Fin 11 → ℤ := ![-798249034, 17231699, 61775030, -124179374, 564894215, 54166666, 45833333, 39097986, -23006522, 71876024, 802083]

theorem cell045Coefficient_decode (i : Fin 11) :
    signedAt cell045Coeff i = cell045CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell045Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell045Coeff i : ℝ)/10^8 ≤
      cell045Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8497153/10^7) (8508750/10^7) i := by
  simp only [cell045Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell045Parameters 13
    8497153 8508750 cell045CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell045Certificate : CellCertificate ⟨13, by decide⟩ ⟨45, by decide⟩ where
  parameters := cell045Parameters
  coeff := cell045Coeff
  data := cell045Rows
  rows := 77
  parameters_valid := cell045Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell045Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell045Coefficient_bound hm hQ i


def cell046CoefficientIntegers : Fin 11 → ℤ := ![-798274047, 17211899, 61775030, -124188398, 565665188, 54166666, 45833333, 39174390, -23020063, 71899054, 802083]

theorem cell046Coefficient_decode (i : Fin 11) :
    signedAt cell046Coeff i = cell046CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell046Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell046Coeff i : ℝ)/10^8 ≤
      cell046Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8508750/10^7) (8520347/10^7) i := by
  simp only [cell046Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell046Parameters 13
    8508750 8520347 cell046CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell046Certificate : CellCertificate ⟨13, by decide⟩ ⟨46, by decide⟩ where
  parameters := cell046Parameters
  coeff := cell046Coeff
  data := cell046Rows
  rows := 77
  parameters_valid := cell046Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell046Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell046Coefficient_bound hm hQ i


def cell047CoefficientIntegers : Fin 11 → ℤ := ![-798299169, 17192099, 61775030, -124197587, 566436161, 54166666, 45833333, 39250829, -23033587, 71922162, 802083]

theorem cell047Coefficient_decode (i : Fin 11) :
    signedAt cell047Coeff i = cell047CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell047Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell047Coeff i : ℝ)/10^8 ≤
      cell047Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8520347/10^7) (8531944/10^7) i := by
  simp only [cell047Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell047Parameters 13
    8520347 8531944 cell047CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell047Certificate : CellCertificate ⟨13, by decide⟩ ⟨47, by decide⟩ where
  parameters := cell047Parameters
  coeff := cell047Coeff
  data := cell047Rows
  rows := 77
  parameters_valid := cell047Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell047Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell047Coefficient_bound hm hQ i


def cell048CoefficientIntegers : Fin 11 → ℤ := ![-798324502, 17172699, 61775030, -124199736, 567207135, 54166666, 45833333, 39334312, -23051202, 71937982, 802083]

theorem cell048Coefficient_decode (i : Fin 11) :
    signedAt cell048Coeff i = cell048CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell048Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell048Coeff i : ℝ)/10^8 ≤
      cell048Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8531944/10^7) (8543542/10^7) i := by
  simp only [cell048Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell048Parameters 13
    8531944 8543542 cell048CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell048Certificate : CellCertificate ⟨13, by decide⟩ ⟨48, by decide⟩ where
  parameters := cell048Parameters
  coeff := cell048Coeff
  data := cell048Rows
  rows := 79
  parameters_valid := cell048Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell048Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell048Coefficient_bound hm hQ i


def cell049CoefficientIntegers : Fin 11 → ℤ := ![-798350091, 17153599, 61775030, -124197527, 567978175, 54166666, 45833333, 39422154, -23071318, 71949323, 802083]

theorem cell049Coefficient_decode (i : Fin 11) :
    signedAt cell049Coeff i = cell049CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell049Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell049Coeff i : ℝ)/10^8 ≤
      cell049Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8543542/10^7) (8555139/10^7) i := by
  simp only [cell049Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell049Parameters 13
    8543542 8555139 cell049CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell049Certificate : CellCertificate ⟨13, by decide⟩ ⟨49, by decide⟩ where
  parameters := cell049Parameters
  coeff := cell049Coeff
  data := cell049Rows
  rows := 81
  parameters_valid := cell049Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell049Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell049Coefficient_bound hm hQ i


def cell050CoefficientIntegers : Fin 11 → ℤ := ![-798375823, 17134499, 61775030, -124195373, 568749148, 54166666, 45833333, 39510029, -23091402, 71960676, 802083]

theorem cell050Coefficient_decode (i : Fin 11) :
    signedAt cell050Coeff i = cell050CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell050Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell050Coeff i : ℝ)/10^8 ≤
      cell050Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8555139/10^7) (8566736/10^7) i := by
  simp only [cell050Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell050Parameters 13
    8555139 8566736 cell050CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell050Certificate : CellCertificate ⟨13, by decide⟩ ⟨50, by decide⟩ where
  parameters := cell050Parameters
  coeff := cell050Coeff
  data := cell050Rows
  rows := 82
  parameters_valid := cell050Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell050Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell050Coefficient_bound hm hQ i


def cell051CoefficientIntegers : Fin 11 → ℤ := ![-798401689, 17115399, 61775030, -124193253, 569520121, 54166666, 45833333, 39597969, -23111469, 71972010, 802083]

theorem cell051Coefficient_decode (i : Fin 11) :
    signedAt cell051Coeff i = cell051CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell051Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell051Coeff i : ℝ)/10^8 ≤
      cell051Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8566736/10^7) (8578333/10^7) i := by
  simp only [cell051Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell051Parameters 13
    8566736 8578333 cell051CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell051Certificate : CellCertificate ⟨13, by decide⟩ ⟨51, by decide⟩ where
  parameters := cell051Parameters
  coeff := cell051Coeff
  data := cell051Rows
  rows := 82
  parameters_valid := cell051Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell051Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell051Coefficient_bound hm hQ i


def cell052CoefficientIntegers : Fin 11 → ℤ := ![-798427771, 17096299, 61775030, -124191104, 570291094, 54166666, 45833333, 39685947, -23131503, 71983356, 802083]

theorem cell052Coefficient_decode (i : Fin 11) :
    signedAt cell052Coeff i = cell052CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell052Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell052Coeff i : ℝ)/10^8 ≤
      cell052Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8578333/10^7) (8589931/10^7) i := by
  simp only [cell052Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell052Parameters 13
    8578333 8589931 cell052CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell052Certificate : CellCertificate ⟨13, by decide⟩ ⟨52, by decide⟩ where
  parameters := cell052Parameters
  coeff := cell052Coeff
  data := cell052Rows
  rows := 84
  parameters_valid := cell052Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell052Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell052Coefficient_bound hm hQ i


def cell053CoefficientIntegers : Fin 11 → ℤ := ![-798453999, 17077199, 61775030, -124188890, 571062134, 54166666, 45833333, 39773994, -23151522, 71994603, 802083]

theorem cell053Coefficient_decode (i : Fin 11) :
    signedAt cell053Coeff i = cell053CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell053Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell053Coeff i : ℝ)/10^8 ≤
      cell053Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8589931/10^7) (8601528/10^7) i := by
  simp only [cell053Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell053Parameters 13
    8589931 8601528 cell053CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell053Certificate : CellCertificate ⟨13, by decide⟩ ⟨53, by decide⟩ where
  parameters := cell053Parameters
  coeff := cell053Coeff
  data := cell053Rows
  rows := 84
  parameters_valid := cell053Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell053Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell053Coefficient_bound hm hQ i


def cell054CoefficientIntegers : Fin 11 → ℤ := ![-798480502, 17058199, 61775030, -124186731, 571833108, 54166666, 45833333, 39862073, -23171508, 72005942, 802083]

theorem cell054Coefficient_decode (i : Fin 11) :
    signedAt cell054Coeff i = cell054CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell054Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell054Coeff i : ℝ)/10^8 ≤
      cell054Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8601528/10^7) (8613125/10^7) i := by
  simp only [cell054Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell054Parameters 13
    8601528 8613125 cell054CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell054Certificate : CellCertificate ⟨13, by decide⟩ ⟨54, by decide⟩ where
  parameters := cell054Parameters
  coeff := cell054Coeff
  data := cell054Rows
  rows := 85
  parameters_valid := cell054Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell054Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell054Coefficient_bound hm hQ i


def cell055CoefficientIntegers : Fin 11 → ℤ := ![-798507078, 17039099, 61775030, -124184635, 572604081, 54166666, 45833333, 39950190, -23191461, 72017293, 802083]

theorem cell055Coefficient_decode (i : Fin 11) :
    signedAt cell055Coeff i = cell055CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell055Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell055Coeff i : ℝ)/10^8 ≤
      cell055Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8613125/10^7) (8624722/10^7) i := by
  simp only [cell055Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell055Parameters 13
    8613125 8624722 cell055CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell055Certificate : CellCertificate ⟨13, by decide⟩ ⟨55, by decide⟩ where
  parameters := cell055Parameters
  coeff := cell055Coeff
  data := cell055Rows
  rows := 87
  parameters_valid := cell055Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell055Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell055Coefficient_bound hm hQ i


def cell056CoefficientIntegers : Fin 11 → ℤ := ![-798533874, 17019999, 61775030, -124182474, 573375054, 54166666, 45833333, 40038371, -23211399, 72028627, 802083]

theorem cell056Coefficient_decode (i : Fin 11) :
    signedAt cell056Coeff i = cell056CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell056Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell056Coeff i : ℝ)/10^8 ≤
      cell056Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8624722/10^7) (8636319/10^7) i := by
  simp only [cell056Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell056Parameters 13
    8624722 8636319 cell056CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell056Certificate : CellCertificate ⟨13, by decide⟩ ⟨56, by decide⟩ where
  parameters := cell056Parameters
  coeff := cell056Coeff
  data := cell056Rows
  rows := 88
  parameters_valid := cell056Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell056Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell056Coefficient_bound hm hQ i


def cell057CoefficientIntegers : Fin 11 → ℤ := ![-798560310, 17239999, 61775030, -125166688, 574146028, 54166666, 45833333, 39330221, -22770246, 72862596, 229166]

theorem cell057Coefficient_decode (i : Fin 11) :
    signedAt cell057Coeff i = cell057CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell057Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell057Coeff i : ℝ)/10^8 ≤
      cell057Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8636319/10^7) (8647917/10^7) i := by
  simp only [cell057Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell057Parameters 13
    8636319 8647917 cell057CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell057Certificate : CellCertificate ⟨13, by decide⟩ ⟨57, by decide⟩ where
  parameters := cell057Parameters
  coeff := cell057Coeff
  data := cell057Rows
  rows := 92
  parameters_valid := cell057Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell057Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell057Coefficient_bound hm hQ i


def cell058CoefficientIntegers : Fin 11 → ℤ := ![-798588127, 20131399, 61775030, -120944146, 434758028, 54166666, 45833333, 28, -17, 66584128, 1849892]

theorem cell058Coefficient_decode (i : Fin 11) :
    signedAt cell058Coeff i = cell058CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell058Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell058Coeff i : ℝ)/10^8 ≤
      cell058Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8647917/10^7) (8659514/10^7) i := by
  simp only [cell058Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell058Parameters 13
    8647917 8659514 cell058CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell058Certificate : CellCertificate ⟨13, by decide⟩ ⟨58, by decide⟩ where
  parameters := cell058Parameters
  coeff := cell058Coeff
  data := cell058Rows
  rows := 101
  parameters_valid := cell058Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell058Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell058Coefficient_bound hm hQ i


def cell059CoefficientIntegers : Fin 11 → ℤ := ![-798611293, 27450399, 61775030, -137819585, 470065697, 54166666, 45833333, 28, -17, 78258527, 1448892]

theorem cell059Coefficient_decode (i : Fin 11) :
    signedAt cell059Coeff i = cell059CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell059Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell059Coeff i : ℝ)/10^8 ≤
      cell059Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8659514/10^7) (8671111/10^7) i := by
  simp only [cell059Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell059Parameters 13
    8659514 8671111 cell059CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell059Certificate : CellCertificate ⟨13, by decide⟩ ⟨59, by decide⟩ where
  parameters := cell059Parameters
  coeff := cell059Coeff
  data := cell059Rows
  rows := 76
  parameters_valid := cell059Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell059Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell059Coefficient_bound hm hQ i


def cell060CoefficientIntegers : Fin 11 → ℤ := ![-798629942, 27449399, 61775030, -137707443, 470210330, 54166666, 45833333, 28, -17, 78146950, 1454484]

theorem cell060Coefficient_decode (i : Fin 11) :
    signedAt cell060Coeff i = cell060CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell060Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell060Coeff i : ℝ)/10^8 ≤
      cell060Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8671111/10^7) (8682708/10^7) i := by
  simp only [cell060Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell060Parameters 13
    8671111 8682708 cell060CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell060Certificate : CellCertificate ⟨13, by decide⟩ ⟨60, by decide⟩ where
  parameters := cell060Parameters
  coeff := cell060Coeff
  data := cell060Rows
  rows := 76
  parameters_valid := cell060Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell060Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell060Coefficient_bound hm hQ i


def cell061CoefficientIntegers : Fin 11 → ℤ := ![-798648840, 27448399, 61775030, -137595541, 470355055, 54166666, 45833333, 28, -17, 78035714, 1460060]

theorem cell061Coefficient_decode (i : Fin 11) :
    signedAt cell061Coeff i = cell061CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell061Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell061Coeff i : ℝ)/10^8 ≤
      cell061Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8682708/10^7) (8694306/10^7) i := by
  simp only [cell061Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell061Parameters 13
    8682708 8694306 cell061CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell061Certificate : CellCertificate ⟨13, by decide⟩ ⟨61, by decide⟩ where
  parameters := cell061Parameters
  coeff := cell061Coeff
  data := cell061Rows
  rows := 76
  parameters_valid := cell061Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell061Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell061Coefficient_bound hm hQ i


def cell062CoefficientIntegers : Fin 11 → ℤ := ![-798667823, 27447399, 61775030, -137483943, 470499846, 54166666, 45833333, 28, -17, 77924705, 1465621]

theorem cell062Coefficient_decode (i : Fin 11) :
    signedAt cell062Coeff i = cell062CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell062Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell062Coeff i : ℝ)/10^8 ≤
      cell062Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8694306/10^7) (8705903/10^7) i := by
  simp only [cell062Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell062Parameters 13
    8694306 8705903 cell062CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell062Certificate : CellCertificate ⟨13, by decide⟩ ⟨62, by decide⟩ where
  parameters := cell062Parameters
  coeff := cell062Coeff
  data := cell062Rows
  rows := 76
  parameters_valid := cell062Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell062Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell062Coefficient_bound hm hQ i


def cell063CoefficientIntegers : Fin 11 → ℤ := ![-798687076, 27446399, 61775030, -137372469, 470644685, 54166666, 45833333, 28, -17, 77813951, 1471166]

theorem cell063Coefficient_decode (i : Fin 11) :
    signedAt cell063Coeff i = cell063CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell063Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell063Coeff i : ℝ)/10^8 ≤
      cell063Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8705903/10^7) (8717500/10^7) i := by
  simp only [cell063Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell063Parameters 13
    8705903 8717500 cell063CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell063Certificate : CellCertificate ⟨13, by decide⟩ ⟨63, by decide⟩ where
  parameters := cell063Parameters
  coeff := cell063Coeff
  data := cell063Rows
  rows := 76
  parameters_valid := cell063Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell063Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell063Coefficient_bound hm hQ i


def cell064CoefficientIntegers : Fin 11 → ℤ := ![-798706353, 27445299, 61775030, -137261275, 470789459, 54166666, 45833333, 28, -17, 77703396, 1476697]

theorem cell064Coefficient_decode (i : Fin 11) :
    signedAt cell064Coeff i = cell064CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell064Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell064Coeff i : ℝ)/10^8 ≤
      cell064Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8717500/10^7) (8729097/10^7) i := by
  simp only [cell064Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell064Parameters 13
    8717500 8729097 cell064CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell064Certificate : CellCertificate ⟨13, by decide⟩ ⟨64, by decide⟩ where
  parameters := cell064Parameters
  coeff := cell064Coeff
  data := cell064Rows
  rows := 76
  parameters_valid := cell064Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell064Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell064Coefficient_bound hm hQ i


def cell065CoefficientIntegers : Fin 11 → ℤ := ![-798725863, 27444299, 61775030, -137150317, 470934346, 54166666, 45833333, 28, -17, 77593099, 1482212]

theorem cell065Coefficient_decode (i : Fin 11) :
    signedAt cell065Coeff i = cell065CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell065Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell065Coeff i : ℝ)/10^8 ≤
      cell065Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8729097/10^7) (8740694/10^7) i := by
  simp only [cell065Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell065Parameters 13
    8729097 8740694 cell065CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell065Certificate : CellCertificate ⟨13, by decide⟩ ⟨65, by decide⟩ where
  parameters := cell065Parameters
  coeff := cell065Coeff
  data := cell065Rows
  rows := 76
  parameters_valid := cell065Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell065Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell065Coefficient_bound hm hQ i


def cell066CoefficientIntegers : Fin 11 → ℤ := ![-798745538, 27443299, 61775030, -137039551, 471079178, 54166666, 45833333, 28, -17, 77483001, 1487713]

theorem cell066Coefficient_decode (i : Fin 11) :
    signedAt cell066Coeff i = cell066CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell066Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell066Coeff i : ℝ)/10^8 ≤
      cell066Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8740694/10^7) (8752292/10^7) i := by
  simp only [cell066Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell066Parameters 13
    8740694 8752292 cell066CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell066Certificate : CellCertificate ⟨13, by decide⟩ ⟨66, by decide⟩ where
  parameters := cell066Parameters
  coeff := cell066Coeff
  data := cell066Rows
  rows := 76
  parameters_valid := cell066Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell066Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell066Coefficient_bound hm hQ i


def cell067CoefficientIntegers : Fin 11 → ℤ := ![-798765294, 27442299, 61775030, -136929097, 471224101, 54166666, 45833333, 28, -17, 77373134, 1493199]

theorem cell067Coefficient_decode (i : Fin 11) :
    signedAt cell067Coeff i = cell067CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell067Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell067Coeff i : ℝ)/10^8 ≤
      cell067Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8752292/10^7) (8763889/10^7) i := by
  simp only [cell067Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell067Parameters 13
    8752292 8763889 cell067CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell067Certificate : CellCertificate ⟨13, by decide⟩ ⟨67, by decide⟩ where
  parameters := cell067Parameters
  coeff := cell067Coeff
  data := cell067Rows
  rows := 77
  parameters_valid := cell067Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell067Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell067Coefficient_bound hm hQ i


def cell068CoefficientIntegers : Fin 11 → ℤ := ![-798785237, 27441299, 61775030, -136818776, 471369100, 54166666, 45833333, 28, -17, 77263441, 1498669]

theorem cell068Coefficient_decode (i : Fin 11) :
    signedAt cell068Coeff i = cell068CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell068Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell068Coeff i : ℝ)/10^8 ≤
      cell068Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8763889/10^7) (8775486/10^7) i := by
  simp only [cell068Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell068Parameters 13
    8763889 8775486 cell068CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell068Certificate : CellCertificate ⟨13, by decide⟩ ⟨68, by decide⟩ where
  parameters := cell068Parameters
  coeff := cell068Coeff
  data := cell068Rows
  rows := 77
  parameters_valid := cell068Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell068Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell068Coefficient_bound hm hQ i


def cell069CoefficientIntegers : Fin 11 → ℤ := ![-798782852, 27694599, 61775030, -59789411, 239591828, 54166666, 45833333, -1, -1, 0, 8994772]

theorem cell069Coefficient_decode (i : Fin 11) :
    signedAt cell069Coeff i = cell069CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell069Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell069Coeff i : ℝ)/10^8 ≤
      cell069Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8775486/10^7) (8787083/10^7) i := by
  simp only [cell069Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell069Parameters 13
    8775486 8787083 cell069CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell069Certificate : CellCertificate ⟨13, by decide⟩ ⟨69, by decide⟩ where
  parameters := cell069Parameters
  coeff := cell069Coeff
  data := cell069Rows
  rows := 108
  parameters_valid := cell069Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell069Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell069Coefficient_bound hm hQ i


def cell070CoefficientIntegers : Fin 11 → ℤ := ![-798803996, 27699099, 61775030, -59793827, 239908454, 54166666, 45833333, -1, -1, 0, 9104252]

theorem cell070Coefficient_decode (i : Fin 11) :
    signedAt cell070Coeff i = cell070CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell070Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell070Coeff i : ℝ)/10^8 ≤
      cell070Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8787083/10^7) (8798681/10^7) i := by
  simp only [cell070Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell070Parameters 13
    8787083 8798681 cell070CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell070Certificate : CellCertificate ⟨13, by decide⟩ ⟨70, by decide⟩ where
  parameters := cell070Parameters
  coeff := cell070Coeff
  data := cell070Rows
  rows := 108
  parameters_valid := cell070Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell070Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell070Coefficient_bound hm hQ i


def cell071CoefficientIntegers : Fin 11 → ℤ := ![-798825194, 27698199, 61775030, -59793143, 240225108, 54166666, 45833333, -1, -1, 0, 9101764]

theorem cell071Coefficient_decode (i : Fin 11) :
    signedAt cell071Coeff i = cell071CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell071Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell071Coeff i : ℝ)/10^8 ≤
      cell071Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8798681/10^7) (8810278/10^7) i := by
  simp only [cell071Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell071Parameters 13
    8798681 8810278 cell071CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell071Certificate : CellCertificate ⟨13, by decide⟩ ⟨71, by decide⟩ where
  parameters := cell071Parameters
  coeff := cell071Coeff
  data := cell071Rows
  rows := 109
  parameters_valid := cell071Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell071Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell071Coefficient_bound hm hQ i


def cell072CoefficientIntegers : Fin 11 → ℤ := ![-798846430, 27697299, 61775030, -59792555, 240541734, 54166666, 45833333, -1, -1, 0, 9099276]

theorem cell072Coefficient_decode (i : Fin 11) :
    signedAt cell072Coeff i = cell072CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell072Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell072Coeff i : ℝ)/10^8 ≤
      cell072Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8810278/10^7) (8821875/10^7) i := by
  simp only [cell072Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell072Parameters 13
    8810278 8821875 cell072CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell072Certificate : CellCertificate ⟨13, by decide⟩ ⟨72, by decide⟩ where
  parameters := cell072Parameters
  coeff := cell072Coeff
  data := cell072Rows
  rows := 110
  parameters_valid := cell072Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell072Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell072Coefficient_bound hm hQ i


def cell073CoefficientIntegers : Fin 11 → ℤ := ![-798867786, 27696399, 61775030, -59791967, 240858359, 54166666, 45833333, -1, -1, 0, 9096788]

theorem cell073Coefficient_decode (i : Fin 11) :
    signedAt cell073Coeff i = cell073CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell073Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell073Coeff i : ℝ)/10^8 ≤
      cell073Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8821875/10^7) (8833472/10^7) i := by
  simp only [cell073Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell073Parameters 13
    8821875 8833472 cell073CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell073Certificate : CellCertificate ⟨13, by decide⟩ ⟨73, by decide⟩ where
  parameters := cell073Parameters
  coeff := cell073Coeff
  data := cell073Rows
  rows := 111
  parameters_valid := cell073Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell073Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell073Coefficient_bound hm hQ i


def cell074CoefficientIntegers : Fin 11 → ℤ := ![-798889324, 27695599, 61775030, -59791379, 241174985, 54166666, 45833333, -1, -1, 0, 9094300]

theorem cell074Coefficient_decode (i : Fin 11) :
    signedAt cell074Coeff i = cell074CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell074Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell074Coeff i : ℝ)/10^8 ≤
      cell074Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8833472/10^7) (8845069/10^7) i := by
  simp only [cell074Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell074Parameters 13
    8833472 8845069 cell074CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell074Certificate : CellCertificate ⟨13, by decide⟩ ⟨74, by decide⟩ where
  parameters := cell074Parameters
  coeff := cell074Coeff
  data := cell074Rows
  rows := 114
  parameters_valid := cell074Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell074Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell074Coefficient_bound hm hQ i


def cell075CoefficientIntegers : Fin 11 → ℤ := ![-798911007, 27694699, 61775030, -59790695, 241491611, 54166666, 45833333, -1, -1, 0, 9091811]

theorem cell075Coefficient_decode (i : Fin 11) :
    signedAt cell075Coeff i = cell075CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell075Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell075Coeff i : ℝ)/10^8 ≤
      cell075Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8845069/10^7) (8856667/10^7) i := by
  simp only [cell075Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell075Parameters 13
    8845069 8856667 cell075CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell075Certificate : CellCertificate ⟨13, by decide⟩ ⟨75, by decide⟩ where
  parameters := cell075Parameters
  coeff := cell075Coeff
  data := cell075Rows
  rows := 115
  parameters_valid := cell075Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell075Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell075Coefficient_bound hm hQ i


def cell076CoefficientIntegers : Fin 11 → ℤ := ![-798932721, 27693799, 61775030, -59790112, 241808265, 54166666, 45833333, -1, -1, 0, 9089323]

theorem cell076Coefficient_decode (i : Fin 11) :
    signedAt cell076Coeff i = cell076CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell076Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell076Coeff i : ℝ)/10^8 ≤
      cell076Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8856667/10^7) (8868264/10^7) i := by
  simp only [cell076Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell076Parameters 13
    8856667 8868264 cell076CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell076Certificate : CellCertificate ⟨13, by decide⟩ ⟨76, by decide⟩ where
  parameters := cell076Parameters
  coeff := cell076Coeff
  data := cell076Rows
  rows := 117
  parameters_valid := cell076Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell076Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell076Coefficient_bound hm hQ i


def cell077CoefficientIntegers : Fin 11 → ℤ := ![-798954559, 27692899, 61775030, -59789524, 242124891, 54166666, 45833333, -1, -1, 0, 9086835]

theorem cell077Coefficient_decode (i : Fin 11) :
    signedAt cell077Coeff i = cell077CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell077Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell077Coeff i : ℝ)/10^8 ≤
      cell077Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8868264/10^7) (8879861/10^7) i := by
  simp only [cell077Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell077Parameters 13
    8868264 8879861 cell077CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell077Certificate : CellCertificate ⟨13, by decide⟩ ⟨77, by decide⟩ where
  parameters := cell077Parameters
  coeff := cell077Coeff
  data := cell077Rows
  rows := 121
  parameters_valid := cell077Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell077Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell077Coefficient_bound hm hQ i


def cell078CoefficientIntegers : Fin 11 → ℤ := ![-798976580, 27692099, 61775030, -59788936, 242441516, 54166666, 45833333, -1, -1, 0, 9084347]

theorem cell078Coefficient_decode (i : Fin 11) :
    signedAt cell078Coeff i = cell078CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell078Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell078Coeff i : ℝ)/10^8 ≤
      cell078Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8879861/10^7) (8891458/10^7) i := by
  simp only [cell078Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell078Parameters 13
    8879861 8891458 cell078CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell078Certificate : CellCertificate ⟨13, by decide⟩ ⟨78, by decide⟩ where
  parameters := cell078Parameters
  coeff := cell078Coeff
  data := cell078Rows
  rows := 124
  parameters_valid := cell078Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell078Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell078Coefficient_bound hm hQ i


def cell079CoefficientIntegers : Fin 11 → ℤ := ![-798998648, 27691199, 61775030, -59788352, 242758142, 54166666, 45833333, -1, -1, 0, 9081029]

theorem cell079Coefficient_decode (i : Fin 11) :
    signedAt cell079Coeff i = cell079CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell079Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell079Coeff i : ℝ)/10^8 ≤
      cell079Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8891458/10^7) (8903056/10^7) i := by
  simp only [cell079Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell079Parameters 13
    8891458 8903056 cell079CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell079Certificate : CellCertificate ⟨13, by decide⟩ ⟨79, by decide⟩ where
  parameters := cell079Parameters
  coeff := cell079Coeff
  data := cell079Rows
  rows := 129
  parameters_valid := cell079Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell079Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell079Coefficient_bound hm hQ i


def cell080CoefficientIntegers : Fin 11 → ℤ := ![-799020934, 27690299, 61775030, -59787668, 243074796, 54166666, 45833333, -1, -1, 0, 9078541]

theorem cell080Coefficient_decode (i : Fin 11) :
    signedAt cell080Coeff i = cell080CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell080Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell080Coeff i : ℝ)/10^8 ≤
      cell080Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8903056/10^7) (8914653/10^7) i := by
  simp only [cell080Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell080Parameters 13
    8903056 8914653 cell080CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell080Certificate : CellCertificate ⟨13, by decide⟩ ⟨80, by decide⟩ where
  parameters := cell080Parameters
  coeff := cell080Coeff
  data := cell080Rows
  rows := 130
  parameters_valid := cell080Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell080Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell080Coefficient_bound hm hQ i


def cell081CoefficientIntegers : Fin 11 → ℤ := ![-799043316, 27689499, 61775030, -59787080, 243391422, 54166666, 45833333, -1, -1, 0, 9076053]

theorem cell081Coefficient_decode (i : Fin 11) :
    signedAt cell081Coeff i = cell081CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell081Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell081Coeff i : ℝ)/10^8 ≤
      cell081Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8914653/10^7) (8926250/10^7) i := by
  simp only [cell081Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell081Parameters 13
    8914653 8926250 cell081CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell081Certificate : CellCertificate ⟨13, by decide⟩ ⟨81, by decide⟩ where
  parameters := cell081Parameters
  coeff := cell081Coeff
  data := cell081Rows
  rows := 132
  parameters_valid := cell081Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell081Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell081Coefficient_bound hm hQ i


def cell082CoefficientIntegers : Fin 11 → ℤ := ![-799065758, 27688599, 61775030, -59786492, 243708047, 54166666, 45833333, -1, -1, 0, 9073565]

theorem cell082Coefficient_decode (i : Fin 11) :
    signedAt cell082Coeff i = cell082CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell082Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell082Coeff i : ℝ)/10^8 ≤
      cell082Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8926250/10^7) (8937847/10^7) i := by
  simp only [cell082Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell082Parameters 13
    8926250 8937847 cell082CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell082Certificate : CellCertificate ⟨13, by decide⟩ ⟨82, by decide⟩ where
  parameters := cell082Parameters
  coeff := cell082Coeff
  data := cell082Rows
  rows := 134
  parameters_valid := cell082Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell082Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell082Coefficient_bound hm hQ i


def cell083CoefficientIntegers : Fin 11 → ℤ := ![-799088320, 27687699, 61775030, -59785904, 244024673, 54166666, 45833333, -1, -1, 0, 9071077]

theorem cell083Coefficient_decode (i : Fin 11) :
    signedAt cell083Coeff i = cell083CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell083Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell083Coeff i : ℝ)/10^8 ≤
      cell083Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8937847/10^7) (8949444/10^7) i := by
  simp only [cell083Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell083Parameters 13
    8937847 8949444 cell083CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell083Certificate : CellCertificate ⟨13, by decide⟩ ⟨83, by decide⟩ where
  parameters := cell083Parameters
  coeff := cell083Coeff
  data := cell083Rows
  rows := 140
  parameters_valid := cell083Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell083Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell083Coefficient_bound hm hQ i


def cell084CoefficientIntegers : Fin 11 → ℤ := ![-799111151, 27686899, 61775030, -59785221, 244341299, 54166666, 45833333, -1, -1, 0, 9068588]

theorem cell084Coefficient_decode (i : Fin 11) :
    signedAt cell084Coeff i = cell084CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell084Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell084Coeff i : ℝ)/10^8 ≤
      cell084Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8949444/10^7) (8961042/10^7) i := by
  simp only [cell084Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell084Parameters 13
    8949444 8961042 cell084CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell084Certificate : CellCertificate ⟨13, by decide⟩ ⟨84, by decide⟩ where
  parameters := cell084Parameters
  coeff := cell084Coeff
  data := cell084Rows
  rows := 143
  parameters_valid := cell084Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell084Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell084Coefficient_bound hm hQ i


def cell085CoefficientIntegers : Fin 11 → ℤ := ![-799133951, 27685999, 61775030, -59784637, 244657953, 54166666, 45833333, -1, -1, 0, 9066100]

theorem cell085Coefficient_decode (i : Fin 11) :
    signedAt cell085Coeff i = cell085CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell085Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell085Coeff i : ℝ)/10^8 ≤
      cell085Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8961042/10^7) (8972639/10^7) i := by
  simp only [cell085Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell085Parameters 13
    8961042 8972639 cell085CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell085Certificate : CellCertificate ⟨13, by decide⟩ ⟨85, by decide⟩ where
  parameters := cell085Parameters
  coeff := cell085Coeff
  data := cell085Rows
  rows := 147
  parameters_valid := cell085Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell085Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell085Coefficient_bound hm hQ i


def cell086CoefficientIntegers : Fin 11 → ℤ := ![-799156875, 27685099, 61775030, -59784049, 244974579, 54166666, 45833333, -1, -1, 0, 9063612]

theorem cell086Coefficient_decode (i : Fin 11) :
    signedAt cell086Coeff i = cell086CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell086Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell086Coeff i : ℝ)/10^8 ≤
      cell086Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8972639/10^7) (8984236/10^7) i := by
  simp only [cell086Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell086Parameters 13
    8972639 8984236 cell086CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell086Certificate : CellCertificate ⟨13, by decide⟩ ⟨86, by decide⟩ where
  parameters := cell086Parameters
  coeff := cell086Coeff
  data := cell086Rows
  rows := 147
  parameters_valid := cell086Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell086Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell086Coefficient_bound hm hQ i


def cell087CoefficientIntegers : Fin 11 → ℤ := ![-799179981, 27684299, 61775030, -59783461, 245291204, 54166666, 45833333, -1, -1, 0, 9061124]

theorem cell087Coefficient_decode (i : Fin 11) :
    signedAt cell087Coeff i = cell087CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell087Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell087Coeff i : ℝ)/10^8 ≤
      cell087Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8984236/10^7) (8995833/10^7) i := by
  simp only [cell087Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell087Parameters 13
    8984236 8995833 cell087CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell087Certificate : CellCertificate ⟨13, by decide⟩ ⟨87, by decide⟩ where
  parameters := cell087Parameters
  coeff := cell087Coeff
  data := cell087Rows
  rows := 150
  parameters_valid := cell087Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell087Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell087Coefficient_bound hm hQ i


def cell088CoefficientIntegers : Fin 11 → ℤ := ![-799203144, 27683399, 61775030, -59782877, 245607830, 54166666, 45833333, -1, -1, 0, 9058636]

theorem cell088Coefficient_decode (i : Fin 11) :
    signedAt cell088Coeff i = cell088CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell088Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell088Coeff i : ℝ)/10^8 ≤
      cell088Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (8995833/10^7) (9007431/10^7) i := by
  simp only [cell088Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell088Parameters 13
    8995833 9007431 cell088CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell088Certificate : CellCertificate ⟨13, by decide⟩ ⟨88, by decide⟩ where
  parameters := cell088Parameters
  coeff := cell088Coeff
  data := cell088Rows
  rows := 152
  parameters_valid := cell088Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell088Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell088Coefficient_bound hm hQ i


def cell089CoefficientIntegers : Fin 11 → ℤ := ![-799226516, 27682499, 61775030, -59782193, 245924484, 54166666, 45833333, -1, -1, 0, 9056147]

theorem cell089Coefficient_decode (i : Fin 11) :
    signedAt cell089Coeff i = cell089CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell089Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell089Coeff i : ℝ)/10^8 ≤
      cell089Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9007431/10^7) (9019028/10^7) i := by
  simp only [cell089Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell089Parameters 13
    9007431 9019028 cell089CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell089Certificate : CellCertificate ⟨13, by decide⟩ ⟨89, by decide⟩ where
  parameters := cell089Parameters
  coeff := cell089Coeff
  data := cell089Rows
  rows := 156
  parameters_valid := cell089Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell089Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell089Coefficient_bound hm hQ i


def cell090CoefficientIntegers : Fin 11 → ℤ := ![-799249923, 27681599, 61775030, -59781605, 246241110, 54166666, 45833333, -1, -1, 0, 9053659]

theorem cell090Coefficient_decode (i : Fin 11) :
    signedAt cell090Coeff i = cell090CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell090Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell090Coeff i : ℝ)/10^8 ≤
      cell090Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9019028/10^7) (9030625/10^7) i := by
  simp only [cell090Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell090Parameters 13
    9019028 9030625 cell090CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell090Certificate : CellCertificate ⟨13, by decide⟩ ⟨90, by decide⟩ where
  parameters := cell090Parameters
  coeff := cell090Coeff
  data := cell090Rows
  rows := 159
  parameters_valid := cell090Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell090Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell090Coefficient_bound hm hQ i


def cell091CoefficientIntegers : Fin 11 → ℤ := ![-799273512, 27680799, 61775030, -59781017, 246557735, 54166666, 45833333, -1, -1, 0, 9051171]

theorem cell091Coefficient_decode (i : Fin 11) :
    signedAt cell091Coeff i = cell091CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell091Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell091Coeff i : ℝ)/10^8 ≤
      cell091Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9030625/10^7) (9042222/10^7) i := by
  simp only [cell091Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell091Parameters 13
    9030625 9042222 cell091CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell091Certificate : CellCertificate ⟨13, by decide⟩ ⟨91, by decide⟩ where
  parameters := cell091Parameters
  coeff := cell091Coeff
  data := cell091Rows
  rows := 164
  parameters_valid := cell091Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell091Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell091Coefficient_bound hm hQ i


def cell092CoefficientIntegers : Fin 11 → ℤ := ![-799316293, 33546299, 61775030, -63833029, 246874361, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell092Coefficient_decode (i : Fin 11) :
    signedAt cell092Coeff i = cell092CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell092Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell092Coeff i : ℝ)/10^8 ≤
      cell092Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9042222/10^7) (9053819/10^7) i := by
  simp only [cell092Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell092Parameters 13
    9042222 9053819 cell092CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell092Certificate : CellCertificate ⟨13, by decide⟩ ⟨92, by decide⟩ where
  parameters := cell092Parameters
  coeff := cell092Coeff
  data := cell092Rows
  rows := 190
  parameters_valid := cell092Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell092Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell092Coefficient_bound hm hQ i


def cell093CoefficientIntegers : Fin 11 → ℤ := ![-799335341, 33753299, 61775030, -63973646, 247190987, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell093Coefficient_decode (i : Fin 11) :
    signedAt cell093Coeff i = cell093CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell093Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell093Coeff i : ℝ)/10^8 ≤
      cell093Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9053819/10^7) (9065417/10^7) i := by
  simp only [cell093Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell093Parameters 13
    9053819 9065417 cell093CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell093Certificate : CellCertificate ⟨13, by decide⟩ ⟨93, by decide⟩ where
  parameters := cell093Parameters
  coeff := cell093Coeff
  data := cell093Rows
  rows := 196
  parameters_valid := cell093Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell093Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell093Coefficient_bound hm hQ i


def cell094CoefficientIntegers : Fin 11 → ℤ := ![-799354368, 33756199, 61775030, -63975662, 247507641, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell094Coefficient_decode (i : Fin 11) :
    signedAt cell094Coeff i = cell094CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell094Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell094Coeff i : ℝ)/10^8 ≤
      cell094Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9065417/10^7) (9077014/10^7) i := by
  simp only [cell094Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell094Parameters 13
    9065417 9077014 cell094CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell094Certificate : CellCertificate ⟨13, by decide⟩ ⟨94, by decide⟩ where
  parameters := cell094Parameters
  coeff := cell094Coeff
  data := cell094Rows
  rows := 199
  parameters_valid := cell094Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell094Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell094Coefficient_bound hm hQ i


def cell095CoefficientIntegers : Fin 11 → ℤ := ![-799373576, 33759199, 61775030, -63977674, 247824267, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell095Coefficient_decode (i : Fin 11) :
    signedAt cell095Coeff i = cell095CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell095Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell095Coeff i : ℝ)/10^8 ≤
      cell095Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9077014/10^7) (9088611/10^7) i := by
  simp only [cell095Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell095Parameters 13
    9077014 9088611 cell095CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell095Certificate : CellCertificate ⟨13, by decide⟩ ⟨95, by decide⟩ where
  parameters := cell095Parameters
  coeff := cell095Coeff
  data := cell095Rows
  rows := 202
  parameters_valid := cell095Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell095Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell095Coefficient_bound hm hQ i


def cell096CoefficientIntegers : Fin 11 → ℤ := ![-799392836, 33762099, 61775030, -63979686, 248140892, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell096Coefficient_decode (i : Fin 11) :
    signedAt cell096Coeff i = cell096CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell096Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell096Coeff i : ℝ)/10^8 ≤
      cell096Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9088611/10^7) (9100208/10^7) i := by
  simp only [cell096Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell096Parameters 13
    9088611 9100208 cell096CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell096Certificate : CellCertificate ⟨13, by decide⟩ ⟨96, by decide⟩ where
  parameters := cell096Parameters
  coeff := cell096Coeff
  data := cell096Rows
  rows := 205
  parameters_valid := cell096Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell096Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell096Coefficient_bound hm hQ i


def cell097CoefficientIntegers : Fin 11 → ℤ := ![-799412209, 33764999, 61775030, -63981702, 248457518, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell097Coefficient_decode (i : Fin 11) :
    signedAt cell097Coeff i = cell097CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell097Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell097Coeff i : ℝ)/10^8 ≤
      cell097Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9100208/10^7) (9111806/10^7) i := by
  simp only [cell097Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell097Parameters 13
    9100208 9111806 cell097CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell097Certificate : CellCertificate ⟨13, by decide⟩ ⟨97, by decide⟩ where
  parameters := cell097Parameters
  coeff := cell097Coeff
  data := cell097Rows
  rows := 212
  parameters_valid := cell097Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell097Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell097Coefficient_bound hm hQ i


def cell098CoefficientIntegers : Fin 11 → ℤ := ![-799431756, 33767999, 61775030, -63983719, 248774172, 54166666, 45833333, -1, -1, 0, 14514386]

theorem cell098Coefficient_decode (i : Fin 11) :
    signedAt cell098Coeff i = cell098CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell098Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell098Coeff i : ℝ)/10^8 ≤
      cell098Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9111806/10^7) (9123403/10^7) i := by
  simp only [cell098Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell098Parameters 13
    9111806 9123403 cell098CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell098Certificate : CellCertificate ⟨13, by decide⟩ ⟨98, by decide⟩ where
  parameters := cell098Parameters
  coeff := cell098Coeff
  data := cell098Rows
  rows := 217
  parameters_valid := cell098Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell098Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell098Coefficient_bound hm hQ i


def cell099CoefficientIntegers : Fin 11 → ℤ := ![-799451047, 34320699, 61775030, -64693558, 250125391, 54166666, 45833333, 29, -17, 337431, 14474696]

theorem cell099Coefficient_decode (i : Fin 11) :
    signedAt cell099Coeff i = cell099CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell099Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell099Coeff i : ℝ)/10^8 ≤
      cell099Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9123403/10^7) (9135000/10^7) i := by
  simp only [cell099Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell099Parameters 13
    9123403 9135000 cell099CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell099Certificate : CellCertificate ⟨13, by decide⟩ ⟨99, by decide⟩ where
  parameters := cell099Parameters
  coeff := cell099Coeff
  data := cell099Rows
  rows := 235
  parameters_valid := cell099Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell099Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell099Coefficient_bound hm hQ i


def cell100CoefficientIntegers : Fin 11 → ℤ := ![-799470394, 34324299, 61775030, -64651575, 250306307, 54166666, 45833333, 29, -17, 292978, 14479946]

theorem cell100Coefficient_decode (i : Fin 11) :
    signedAt cell100Coeff i = cell100CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell100Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell100Coeff i : ℝ)/10^8 ≤
      cell100Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9135000/10^7) (9146597/10^7) i := by
  simp only [cell100Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell100Parameters 13
    9135000 9146597 cell100CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell100Certificate : CellCertificate ⟨13, by decide⟩ ⟨100, by decide⟩ where
  parameters := cell100Parameters
  coeff := cell100Coeff
  data := cell100Rows
  rows := 247
  parameters_valid := cell100Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell100Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell100Coefficient_bound hm hQ i


def cell101CoefficientIntegers : Fin 11 → ℤ := ![-799489753, 34327799, 61775030, -64609609, 250486967, 54166666, 45833333, 29, -17, 248499, 14485193]

theorem cell101Coefficient_decode (i : Fin 11) :
    signedAt cell101Coeff i = cell101CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell101Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell101Coeff i : ℝ)/10^8 ≤
      cell101Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9146597/10^7) (9158194/10^7) i := by
  simp only [cell101Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell101Parameters 13
    9146597 9158194 cell101CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell101Certificate : CellCertificate ⟨13, by decide⟩ ⟨101, by decide⟩ where
  parameters := cell101Parameters
  coeff := cell101Coeff
  data := cell101Rows
  rows := 250
  parameters_valid := cell101Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell101Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell101Coefficient_bound hm hQ i


def cell102CoefficientIntegers : Fin 11 → ℤ := ![-799509337, 34331399, 61775030, -64567654, 250667645, 54166666, 45833333, 29, -17, 204083, 14490425]

theorem cell102Coefficient_decode (i : Fin 11) :
    signedAt cell102Coeff i = cell102CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell102Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell102Coeff i : ℝ)/10^8 ≤
      cell102Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9158194/10^7) (9169792/10^7) i := by
  simp only [cell102Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell102Parameters 13
    9158194 9169792 cell102CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell102Certificate : CellCertificate ⟨13, by decide⟩ ⟨102, by decide⟩ where
  parameters := cell102Parameters
  coeff := cell102Coeff
  data := cell102Rows
  rows := 270
  parameters_valid := cell102Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell102Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell102Coefficient_bound hm hQ i


def cell103CoefficientIntegers : Fin 11 → ℤ := ![-799528716, 34768899, 61775030, -65441322, 252769534, 54166666, 45833333, 29, -17, 784778, 14422315]

theorem cell103Coefficient_decode (i : Fin 11) :
    signedAt cell103Coeff i = cell103CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell103Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell103Coeff i : ℝ)/10^8 ≤
      cell103Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9169792/10^7) (9181389/10^7) i := by
  simp only [cell103Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell103Parameters 13
    9169792 9181389 cell103CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell103Certificate : CellCertificate ⟨13, by decide⟩ ⟨103, by decide⟩ where
  parameters := cell103Parameters
  coeff := cell103Coeff
  data := cell103Rows
  rows := 283
  parameters_valid := cell103Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell103Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell103Coefficient_bound hm hQ i


def cell104CoefficientIntegers : Fin 11 → ℤ := ![-799548264, 34773899, 61775030, -65408505, 252925415, 54166666, 45833333, 29, -17, 748450, 14428559]

theorem cell104Coefficient_decode (i : Fin 11) :
    signedAt cell104Coeff i = cell104CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell104Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell104Coeff i : ℝ)/10^8 ≤
      cell104Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9181389/10^7) (9192986/10^7) i := by
  simp only [cell104Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell104Parameters 13
    9181389 9192986 cell104CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell104Certificate : CellCertificate ⟨13, by decide⟩ ⟨104, by decide⟩ where
  parameters := cell104Parameters
  coeff := cell104Coeff
  data := cell104Rows
  rows := 298
  parameters_valid := cell104Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell104Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell104Coefficient_bound hm hQ i


def cell105CoefficientIntegers : Fin 11 → ℤ := ![-799567403, 35376999, 61775030, -66629333, 255707961, 54166666, 45833333, 29, -17, 1566248, 14334784]

theorem cell105Coefficient_decode (i : Fin 11) :
    signedAt cell105Coeff i = cell105CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell105Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell105Coeff i : ℝ)/10^8 ≤
      cell105Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9192986/10^7) (9204583/10^7) i := by
  simp only [cell105Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell105Parameters 13
    9192986 9204583 cell105CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell105Certificate : CellCertificate ⟨13, by decide⟩ ⟨105, by decide⟩ where
  parameters := cell105Parameters
  coeff := cell105Coeff
  data := cell105Rows
  rows := 312
  parameters_valid := cell105Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell105Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell105Coefficient_bound hm hQ i


def cell106CoefficientIntegers : Fin 11 → ℤ := ![-799586587, 35380099, 61775030, -66585653, 255889800, 54166666, 45833333, 29, -17, 1520418, 14340135]

theorem cell106Coefficient_decode (i : Fin 11) :
    signedAt cell106Coeff i = cell106CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell106Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell106Coeff i : ℝ)/10^8 ≤
      cell106Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9204583/10^7) (9216181/10^7) i := by
  simp only [cell106Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell106Parameters 13
    9204583 9216181 cell106CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell106Certificate : CellCertificate ⟨13, by decide⟩ ⟨106, by decide⟩ where
  parameters := cell106Parameters
  coeff := cell106Coeff
  data := cell106Rows
  rows := 328
  parameters_valid := cell106Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell106Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell106Coefficient_bound hm hQ i


def cell107CoefficientIntegers : Fin 11 → ℤ := ![-799605913, 35383299, 61775030, -66542089, 256071404, 54166666, 45833333, 29, -17, 1474662, 14345483]

theorem cell107Coefficient_decode (i : Fin 11) :
    signedAt cell107Coeff i = cell107CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell107Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell107Coeff i : ℝ)/10^8 ≤
      cell107Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9216181/10^7) (9227778/10^7) i := by
  simp only [cell107Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell107Parameters 13
    9216181 9227778 cell107CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell107Certificate : CellCertificate ⟨13, by decide⟩ ⟨107, by decide⟩ where
  parameters := cell107Parameters
  coeff := cell107Coeff
  data := cell107Rows
  rows := 349
  parameters_valid := cell107Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell107Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell107Coefficient_bound hm hQ i


def cell108CoefficientIntegers : Fin 11 → ℤ := ![-799622902, 42460499, 61775030, -189473686, 613466464, 54166666, 45833333, -1, -1, 119795986, 802083]

theorem cell108Coefficient_decode (i : Fin 11) :
    signedAt cell108Coeff i = cell108CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell108Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell108Coeff i : ℝ)/10^8 ≤
      cell108Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9227778/10^7) (9239375/10^7) i := by
  simp only [cell108Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell108Parameters 13
    9227778 9239375 cell108CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell108Certificate : CellCertificate ⟨13, by decide⟩ ⟨108, by decide⟩ where
  parameters := cell108Parameters
  coeff := cell108Coeff
  data := cell108Rows
  rows := 127
  parameters_valid := cell108Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell108Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell108Coefficient_bound hm hQ i


def cell109CoefficientIntegers : Fin 11 → ℤ := ![-799635071, 43500199, 61775030, -190258630, 614237438, 54166666, 45833333, -1, -1, 119869771, 1489583]

theorem cell109Coefficient_decode (i : Fin 11) :
    signedAt cell109Coeff i = cell109CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell109Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell109Coeff i : ℝ)/10^8 ≤
      cell109Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9239375/10^7) (9250972/10^7) i := by
  simp only [cell109Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell109Parameters 13
    9239375 9250972 cell109CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell109Certificate : CellCertificate ⟨13, by decide⟩ ⟨109, by decide⟩ where
  parameters := cell109Parameters
  coeff := cell109Coeff
  data := cell109Rows
  rows := 128
  parameters_valid := cell109Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell109Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell109Coefficient_bound hm hQ i


def cell110CoefficientIntegers : Fin 11 → ℤ := ![-799645643, 49391999, 61775030, -85688429, 285794718, 54166666, 45833333, 30, -17, 10994068, 24621087]

theorem cell110Coefficient_decode (i : Fin 11) :
    signedAt cell110Coeff i = cell110CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell110Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell110Coeff i : ℝ)/10^8 ≤
      cell110Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9250972/10^7) (9262569/10^7) i := by
  simp only [cell110Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell110Parameters 13
    9250972 9262569 cell110CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell110Certificate : CellCertificate ⟨13, by decide⟩ ⟨110, by decide⟩ where
  parameters := cell110Parameters
  coeff := cell110Coeff
  data := cell110Rows
  rows := 332
  parameters_valid := cell110Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell110Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell110Coefficient_bound hm hQ i


def cell111CoefficientIntegers : Fin 11 → ℤ := ![-799654041, 49401399, 61775030, -85650218, 285997101, 54166666, 45833333, 30, -17, 10949262, 24632027]

theorem cell111Coefficient_decode (i : Fin 11) :
    signedAt cell111Coeff i = cell111CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell111Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell111Coeff i : ℝ)/10^8 ≤
      cell111Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9262569/10^7) (9274167/10^7) i := by
  simp only [cell111Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell111Parameters 13
    9262569 9274167 cell111CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell111Certificate : CellCertificate ⟨13, by decide⟩ ⟨111, by decide⟩ where
  parameters := cell111Parameters
  coeff := cell111Coeff
  data := cell111Rows
  rows := 344
  parameters_valid := cell111Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell111Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell111Coefficient_bound hm hQ i


def cell112CoefficientIntegers : Fin 11 → ℤ := ![-799662618, 49410799, 61775030, -85611941, 286199309, 54166666, 45833333, 30, -17, 10904467, 24642953]

theorem cell112Coefficient_decode (i : Fin 11) :
    signedAt cell112Coeff i = cell112CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell112Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell112Coeff i : ℝ)/10^8 ≤
      cell112Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9274167/10^7) (9285764/10^7) i := by
  simp only [cell112Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell112Parameters 13
    9274167 9285764 cell112CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell112Certificate : CellCertificate ⟨13, by decide⟩ ⟨112, by decide⟩ where
  parameters := cell112Parameters
  coeff := cell112Coeff
  data := cell112Rows
  rows := 363
  parameters_valid := cell112Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell112Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell112Coefficient_bound hm hQ i


def cell113CoefficientIntegers : Fin 11 → ℤ := ![-799671368, 49420199, 61775030, -85573622, 286401376, 54166666, 45833333, 30, -17, 10859700, 24653860]

theorem cell113Coefficient_decode (i : Fin 11) :
    signedAt cell113Coeff i = cell113CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell113Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell113Coeff i : ℝ)/10^8 ≤
      cell113Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9285764/10^7) (9297361/10^7) i := by
  simp only [cell113Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell113Parameters 13
    9285764 9297361 cell113CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell113Certificate : CellCertificate ⟨13, by decide⟩ ⟨113, by decide⟩ where
  parameters := cell113Parameters
  coeff := cell113Coeff
  data := cell113Rows
  rows := 380
  parameters_valid := cell113Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell113Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell113Coefficient_bound hm hQ i


def cell114CoefficientIntegers : Fin 11 → ℤ := ![-799679931, 49806999, 61775030, -86351769, 288325947, 54166666, 45833333, 30, -17, 11383592, 24544316]

theorem cell114Coefficient_decode (i : Fin 11) :
    signedAt cell114Coeff i = cell114CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell114Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell114Coeff i : ℝ)/10^8 ≤
      cell114Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9297361/10^7) (9308958/10^7) i := by
  simp only [cell114Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell114Parameters 13
    9297361 9308958 cell114CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell114Certificate : CellCertificate ⟨13, by decide⟩ ⟨114, by decide⟩ where
  parameters := cell114Parameters
  coeff := cell114Coeff
  data := cell114Rows
  rows := 391
  parameters_valid := cell114Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell114Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell114Coefficient_bound hm hQ i


def cell115CoefficientIntegers : Fin 11 → ℤ := ![-799688515, 49816299, 61775030, -86313247, 288527988, 54166666, 45833333, 30, -17, 11338587, 24555320]

theorem cell115Coefficient_decode (i : Fin 11) :
    signedAt cell115Coeff i = cell115CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell115Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell115Coeff i : ℝ)/10^8 ≤
      cell115Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9308958/10^7) (9320556/10^7) i := by
  simp only [cell115Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell115Parameters 13
    9308958 9320556 cell115CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell115Certificate : CellCertificate ⟨13, by decide⟩ ⟨115, by decide⟩ where
  parameters := cell115Parameters
  coeff := cell115Coeff
  data := cell115Rows
  rows := 411
  parameters_valid := cell115Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell115Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell115Coefficient_bound hm hQ i


def cell116CoefficientIntegers : Fin 11 → ℤ := ![-799696960, 50671299, 61775030, -88089150, 292554543, 54166666, 45833333, 30, -17, 12554502, 24299584]

theorem cell116Coefficient_decode (i : Fin 11) :
    signedAt cell116Coeff i = cell116CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell116Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell116Coeff i : ℝ)/10^8 ≤
      cell116Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9320556/10^7) (9332153/10^7) i := by
  simp only [cell116Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell116Parameters 13
    9320556 9332153 cell116CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell116Certificate : CellCertificate ⟨13, by decide⟩ ⟨116, by decide⟩ where
  parameters := cell116Parameters
  coeff := cell116Coeff
  data := cell116Rows
  rows := 427
  parameters_valid := cell116Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell116Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell116Coefficient_bound hm hQ i


def cell117CoefficientIntegers : Fin 11 → ℤ := ![-799705156, 50680599, 61775030, -88050121, 292757198, 54166666, 45833333, 30, -17, 12509036, 24310823]

theorem cell117Coefficient_decode (i : Fin 11) :
    signedAt cell117Coeff i = cell117CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell117Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell117Coeff i : ℝ)/10^8 ≤
      cell117Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9332153/10^7) (9343750/10^7) i := by
  simp only [cell117Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell117Parameters 13
    9332153 9343750 cell117CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell117Certificate : CellCertificate ⟨13, by decide⟩ ⟨117, by decide⟩ where
  parameters := cell117Parameters
  coeff := cell117Coeff
  data := cell117Rows
  rows := 447
  parameters_valid := cell117Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell117Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell117Coefficient_bound hm hQ i


def cell118CoefficientIntegers : Fin 11 → ℤ := ![-799713417, 50689899, 61775030, -88011154, 292959732, 54166666, 45833333, 30, -17, 12463583, 24322042]

theorem cell118Coefficient_decode (i : Fin 11) :
    signedAt cell118Coeff i = cell118CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell118Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell118Coeff i : ℝ)/10^8 ≤
      cell118Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9343750/10^7) (9355347/10^7) i := by
  simp only [cell118Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell118Parameters 13
    9343750 9355347 cell118CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell118Certificate : CellCertificate ⟨13, by decide⟩ ⟨118, by decide⟩ where
  parameters := cell118Parameters
  coeff := cell118Coeff
  data := cell118Rows
  rows := 474
  parameters_valid := cell118Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell118Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell118Coefficient_bound hm hQ i


def cell119CoefficientIntegers : Fin 11 → ℤ := ![-799721767, 50699199, 61775030, -87972247, 293162147, 54166666, 45833333, 30, -17, 12418171, 24333241]

theorem cell119Coefficient_decode (i : Fin 11) :
    signedAt cell119Coeff i = cell119CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell119Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell119Coeff i : ℝ)/10^8 ≤
      cell119Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9355347/10^7) (9366944/10^7) i := by
  simp only [cell119Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell119Parameters 13
    9355347 9366944 cell119CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell119Certificate : CellCertificate ⟨13, by decide⟩ ⟨119, by decide⟩ where
  parameters := cell119Parameters
  coeff := cell119Coeff
  data := cell119Rows
  rows := 508
  parameters_valid := cell119Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell119Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell119Coefficient_bound hm hQ i


def cell120CoefficientIntegers : Fin 11 → ℤ := ![-799730145, 50930699, 61775030, -88403486, 294353873, 54166666, 45833333, 30, -17, 12698162, 24275762]

theorem cell120Coefficient_decode (i : Fin 11) :
    signedAt cell120Coeff i = cell120CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell120Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell120Coeff i : ℝ)/10^8 ≤
      cell120Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9366944/10^7) (9378542/10^7) i := by
  simp only [cell120Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell120Parameters 13
    9366944 9378542 cell120CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell120Certificate : CellCertificate ⟨13, by decide⟩ ⟨120, by decide⟩ where
  parameters := cell120Parameters
  coeff := cell120Coeff
  data := cell120Rows
  rows := 560
  parameters_valid := cell120Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell120Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell120Coefficient_bound hm hQ i


def cell121CoefficientIntegers : Fin 11 → ℤ := ![-799738536, 50939799, 61775030, -88364127, 294555526, 54166666, 45833333, 30, -17, 12652418, 24287046]

theorem cell121Coefficient_decode (i : Fin 11) :
    signedAt cell121Coeff i = cell121CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell121Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell121Coeff i : ℝ)/10^8 ≤
      cell121Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9378542/10^7) (9390139/10^7) i := by
  simp only [cell121Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell121Parameters 13
    9378542 9390139 cell121CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell121Certificate : CellCertificate ⟨13, by decide⟩ ⟨121, by decide⟩ where
  parameters := cell121Parameters
  coeff := cell121Coeff
  data := cell121Rows
  rows := 644
  parameters_valid := cell121Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell121Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell121Coefficient_bound hm hQ i


def cell122CoefficientIntegers : Fin 11 → ℤ := ![-799746448, 51893099, 61775030, -90307250, 298924088, 54166666, 45833333, 30, -17, 13975331, 24009860]

theorem cell122Coefficient_decode (i : Fin 11) :
    signedAt cell122Coeff i = cell122CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell122Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell122Coeff i : ℝ)/10^8 ≤
      cell122Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9390139/10^7) (9401736/10^7) i := by
  simp only [cell122Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell122Parameters 13
    9390139 9401736 cell122CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell122Certificate : CellCertificate ⟨13, by decide⟩ ⟨122, by decide⟩ where
  parameters := cell122Parameters
  coeff := cell122Coeff
  data := cell122Rows
  rows := 789
  parameters_valid := cell122Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell122Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell122Coefficient_bound hm hQ i


def cell123CoefficientIntegers : Fin 11 → ℤ := ![-799744581, 55385399, 61775030, -95297488, 307468921, 54166666, 45833333, 30, -17, 16583010, 26149776]

theorem cell123Coefficient_decode (i : Fin 11) :
    signedAt cell123Coeff i = cell123CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell123Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell123Coeff i : ℝ)/10^8 ≤
      cell123Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9401736/10^7) (9413333/10^7) i := by
  simp only [cell123Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell123Parameters 13
    9401736 9413333 cell123CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell123Certificate : CellCertificate ⟨13, by decide⟩ ⟨123, by decide⟩ where
  parameters := cell123Parameters
  coeff := cell123Coeff
  data := cell123Rows
  rows := 709
  parameters_valid := cell123Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell123Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell123Coefficient_bound hm hQ i


def cell124CoefficientIntegers : Fin 11 → ℤ := ![-799749823, 55447699, 61775030, -95369342, 307896190, 54166666, 45833333, 30, -17, 16613941, 26146078]

theorem cell124Coefficient_decode (i : Fin 11) :
    signedAt cell124Coeff i = cell124CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell124Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell124Coeff i : ℝ)/10^8 ≤
      cell124Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9413333/10^7) (9424931/10^7) i := by
  simp only [cell124Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell124Parameters 13
    9413333 9424931 cell124CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell124Certificate : CellCertificate ⟨13, by decide⟩ ⟨124, by decide⟩ where
  parameters := cell124Parameters
  coeff := cell124Coeff
  data := cell124Rows
  rows := 863
  parameters_valid := cell124Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell124Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell124Coefficient_bound hm hQ i


def cell125CoefficientIntegers : Fin 11 → ℤ := ![-799749329, 58542899, 61775030, -200837412, 626573277, 54166666, 45833333, -1, -1, 120511700, 2005208]

theorem cell125Coefficient_decode (i : Fin 11) :
    signedAt cell125Coeff i = cell125CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell125Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell125Coeff i : ℝ)/10^8 ≤
      cell125Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9424931/10^7) (9436528/10^7) i := by
  simp only [cell125Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell125Parameters 13
    9424931 9436528 cell125CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell125Certificate : CellCertificate ⟨13, by decide⟩ ⟨125, by decide⟩ where
  parameters := cell125Parameters
  coeff := cell125Coeff
  data := cell125Rows
  rows := 384
  parameters_valid := cell125Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell125Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell125Coefficient_bound hm hQ i


def cell126CoefficientIntegers : Fin 11 → ℤ := ![-799752113, 59546799, 61775030, -101116728, 317533127, 54166666, 45833333, 30, -17, 19556401, 28839262]

theorem cell126Coefficient_decode (i : Fin 11) :
    signedAt cell126Coeff i = cell126CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell126Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell126Coeff i : ℝ)/10^8 ≤
      cell126Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9436528/10^7) (9448125/10^7) i := by
  simp only [cell126Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell126Parameters 13
    9436528 9448125 cell126CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell126Certificate : CellCertificate ⟨13, by decide⟩ ⟨126, by decide⟩ where
  parameters := cell126Parameters
  coeff := cell126Coeff
  data := cell126Rows
  rows := 996
  parameters_valid := cell126Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell126Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell126Coefficient_bound hm hQ i


def cell127CoefficientIntegers : Fin 11 → ℤ := ![-799753967, 60801899, 61775030, -103187685, 321615592, 54166666, 45833333, 30, -17, 20788321, 29169261]

theorem cell127Coefficient_decode (i : Fin 11) :
    signedAt cell127Coeff i = cell127CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell127Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell127Coeff i : ℝ)/10^8 ≤
      cell127Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9448125/10^7) (9459722/10^7) i := by
  simp only [cell127Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell127Parameters 13
    9448125 9459722 cell127CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell127Certificate : CellCertificate ⟨13, by decide⟩ ⟨127, by decide⟩ where
  parameters := cell127Parameters
  coeff := cell127Coeff
  data := cell127Rows
  rows := 1211
  parameters_valid := cell127Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell127Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell127Coefficient_bound hm hQ i


def cell128CoefficientIntegers : Fin 11 → ℤ := ![-799755006, 62098699, 61775030, -105606519, 326693958, 54166666, 45833333, 30, -17, 22344095, 29395730]

theorem cell128Coefficient_decode (i : Fin 11) :
    signedAt cell128Coeff i = cell128CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell128Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell128Coeff i : ℝ)/10^8 ≤
      cell128Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9459722/10^7) (9471319/10^7) i := by
  simp only [cell128Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell128Parameters 13
    9459722 9471319 cell128CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell128Certificate : CellCertificate ⟨13, by decide⟩ ⟨128, by decide⟩ where
  parameters := cell128Parameters
  coeff := cell128Coeff
  data := cell128Rows
  rows := 1529
  parameters_valid := cell128Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell128Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell128Coefficient_bound hm hQ i


def cell129CoefficientIntegers : Fin 11 → ℤ := ![-799755153, 63058699, 61775030, -107747534, 331622985, 54166666, 45833333, 30, -17, 23849377, 29449052]

theorem cell129Coefficient_decode (i : Fin 11) :
    signedAt cell129Coeff i = cell129CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell129Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell129Coeff i : ℝ)/10^8 ≤
      cell129Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9471319/10^7) (9482917/10^7) i := by
  simp only [cell129Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell129Parameters 13
    9471319 9482917 cell129CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell129Certificate : CellCertificate ⟨13, by decide⟩ ⟨129, by decide⟩ where
  parameters := cell129Parameters
  coeff := cell129Coeff
  data := cell129Rows
  rows := 1563
  parameters_valid := cell129Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell129Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell129Coefficient_bound hm hQ i


def cell130CoefficientIntegers : Fin 11 → ℤ := ![-799754907, 63414899, 61775030, -108513843, 333641072, 54166666, 45833333, 30, -17, 24379875, 29468707]

theorem cell130Coefficient_decode (i : Fin 11) :
    signedAt cell130Coeff i = cell130CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell130Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell130Coeff i : ℝ)/10^8 ≤
      cell130Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9482917/10^7) (9494514/10^7) i := by
  simp only [cell130Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell130Parameters 13
    9482917 9494514 cell130CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell130Certificate : CellCertificate ⟨13, by decide⟩ ⟨130, by decide⟩ where
  parameters := cell130Parameters
  coeff := cell130Coeff
  data := cell130Rows
  rows := 1449
  parameters_valid := cell130Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell130Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell130Coefficient_bound hm hQ i


def cell131CoefficientIntegers : Fin 11 → ℤ := ![-799753598, 64380699, 61775030, -182333113, 559759706, 54166666, 45833333, 30, -17, 98047350, 8726974]

theorem cell131Coefficient_decode (i : Fin 11) :
    signedAt cell131Coeff i = cell131CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell131Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell131Coeff i : ℝ)/10^8 ≤
      cell131Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9494514/10^7) (9506111/10^7) i := by
  simp only [cell131Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell131Parameters 13
    9494514 9506111 cell131CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell131Certificate : CellCertificate ⟨13, by decide⟩ ⟨131, by decide⟩ where
  parameters := cell131Parameters
  coeff := cell131Coeff
  data := cell131Rows
  rows := 697
  parameters_valid := cell131Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell131Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell131Coefficient_bound hm hQ i


def cell132CoefficientIntegers : Fin 11 → ℤ := ![-799752711, 65149499, 61775030, -111541041, 340017810, 54166666, 45833333, 30, -17, 26238855, 30115909]

theorem cell132Coefficient_decode (i : Fin 11) :
    signedAt cell132Coeff i = cell132CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell132Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell132Coeff i : ℝ)/10^8 ≤
      cell132Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9506111/10^7) (9517708/10^7) i := by
  simp only [cell132Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell132Parameters 13
    9506111 9517708 cell132CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell132Certificate : CellCertificate ⟨13, by decide⟩ ⟨132, by decide⟩ where
  parameters := cell132Parameters
  coeff := cell132Coeff
  data := cell132Rows
  rows := 974
  parameters_valid := cell132Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell132Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell132Coefficient_bound hm hQ i


def cell133CoefficientIntegers : Fin 11 → ℤ := ![-799750262, 67127099, 61775030, -115461895, 348259598, 54166666, 45833333, 30, -17, 28838333, 30572307]

theorem cell133Coefficient_decode (i : Fin 11) :
    signedAt cell133Coeff i = cell133CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell133Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell133Coeff i : ℝ)/10^8 ≤
      cell133Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9517708/10^7) (9529306/10^7) i := by
  simp only [cell133Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell133Parameters 13
    9517708 9529306 cell133CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell133Certificate : CellCertificate ⟨13, by decide⟩ ⟨133, by decide⟩ where
  parameters := cell133Parameters
  coeff := cell133Coeff
  data := cell133Rows
  rows := 825
  parameters_valid := cell133Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell133Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell133Coefficient_bound hm hQ i


def cell134CoefficientIntegers : Fin 11 → ℤ := ![-799747262, 67145399, 61775030, -115449372, 348553425, 54166666, 45833333, 30, -17, 28813264, 30585322]

theorem cell134Coefficient_decode (i : Fin 11) :
    signedAt cell134Coeff i = cell134CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell134Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell134Coeff i : ℝ)/10^8 ≤
      cell134Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9529306/10^7) (9540903/10^7) i := by
  simp only [cell134Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell134Parameters 13
    9529306 9540903 cell134CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell134Certificate : CellCertificate ⟨13, by decide⟩ ⟨134, by decide⟩ where
  parameters := cell134Parameters
  coeff := cell134Coeff
  data := cell134Rows
  rows := 700
  parameters_valid := cell134Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell134Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell134Coefficient_bound hm hQ i


def cell135CoefficientIntegers : Fin 11 → ℤ := ![-799742982, 68497699, 61775030, -120245646, 361053434, 54166666, 45833333, 30, -17, 32765220, 29382917]

theorem cell135Coefficient_decode (i : Fin 11) :
    signedAt cell135Coeff i = cell135CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell135Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell135Coeff i : ℝ)/10^8 ≤
      cell135Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9540903/10^7) (9552500/10^7) i := by
  simp only [cell135Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell135Parameters 13
    9540903 9552500 cell135CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell135Certificate : CellCertificate ⟨13, by decide⟩ ⟨135, by decide⟩ where
  parameters := cell135Parameters
  coeff := cell135Coeff
  data := cell135Rows
  rows := 608
  parameters_valid := cell135Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell135Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell135Coefficient_bound hm hQ i


def cell136CoefficientIntegers : Fin 11 → ℤ := ![-799741350, 68644099, 61775030, -120564319, 360583948, 54166666, 45833333, 31, -17, 32983972, 29473252]

theorem cell136Coefficient_decode (i : Fin 11) :
    signedAt cell136Coeff i = cell136CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell136Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell136Coeff i : ℝ)/10^8 ≤
      cell136Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9552500/10^7) (9564097/10^7) i := by
  simp only [cell136Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell136Parameters 13
    9552500 9564097 cell136CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell136Certificate : CellCertificate ⟨13, by decide⟩ ⟨136, by decide⟩ where
  parameters := cell136Parameters
  coeff := cell136Coeff
  data := cell136Rows
  rows := 588
  parameters_valid := cell136Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell136Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell136Coefficient_bound hm hQ i


def cell137CoefficientIntegers : Fin 11 → ℤ := ![-799737136, 68658499, 61775030, -120539880, 360918033, 54166666, 45833333, 31, -17, 32949742, 29483550]

theorem cell137Coefficient_decode (i : Fin 11) :
    signedAt cell137Coeff i = cell137CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell137Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell137Coeff i : ℝ)/10^8 ≤
      cell137Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9564097/10^7) (9575694/10^7) i := by
  simp only [cell137Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell137Parameters 13
    9564097 9575694 cell137CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell137Certificate : CellCertificate ⟨13, by decide⟩ ⟨137, by decide⟩ where
  parameters := cell137Parameters
  coeff := cell137Coeff
  data := cell137Rows
  rows := 527
  parameters_valid := cell137Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell137Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell137Coefficient_bound hm hQ i


def cell138CoefficientIntegers : Fin 11 → ℤ := ![-799732471, 69110499, 61775030, -122033690, 365028711, 54166666, 45833333, 31, -17, 34161016, 29119149]

theorem cell138Coefficient_decode (i : Fin 11) :
    signedAt cell138Coeff i = cell138CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell138Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell138Coeff i : ℝ)/10^8 ≤
      cell138Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9575694/10^7) (9587292/10^7) i := by
  simp only [cell138Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell138Parameters 13
    9575694 9587292 cell138CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell138Certificate : CellCertificate ⟨13, by decide⟩ ⟨138, by decide⟩ where
  parameters := cell138Parameters
  coeff := cell138Coeff
  data := cell138Rows
  rows := 482
  parameters_valid := cell138Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell138Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell138Coefficient_bound hm hQ i


def cell139CoefficientIntegers : Fin 11 → ℤ := ![-799728237, 69125299, 61775030, -122009853, 365368054, 54166666, 45833333, 31, -17, 34127164, 29129333]

theorem cell139Coefficient_decode (i : Fin 11) :
    signedAt cell139Coeff i = cell139CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell139Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell139Coeff i : ℝ)/10^8 ≤
      cell139Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9587292/10^7) (9598889/10^7) i := by
  simp only [cell139Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell139Parameters 13
    9587292 9598889 cell139CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell139Certificate : CellCertificate ⟨13, by decide⟩ ⟨139, by decide⟩ where
  parameters := cell139Parameters
  coeff := cell139Coeff
  data := cell139Rows
  rows := 461
  parameters_valid := cell139Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell139Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell139Coefficient_bound hm hQ i


def cell140CoefficientIntegers : Fin 11 → ℤ := ![-799722941, 70765299, 61775030, -127451695, 379220716, 54166666, 45833333, 31, -17, 38548252, 27802079]

theorem cell140Coefficient_decode (i : Fin 11) :
    signedAt cell140Coeff i = cell140CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell140Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell140Coeff i : ℝ)/10^8 ≤
      cell140Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9598889/10^7) (9610486/10^7) i := by
  simp only [cell140Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell140Parameters 13
    9598889 9610486 cell140CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell140Certificate : CellCertificate ⟨13, by decide⟩ ⟨140, by decide⟩ where
  parameters := cell140Parameters
  coeff := cell140Coeff
  data := cell140Rows
  rows := 415
  parameters_valid := cell140Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell140Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell140Coefficient_bound hm hQ i


def cell141CoefficientIntegers : Fin 11 → ℤ := ![-799707406, 74881099, 61775030, -214744673, 638909049, 54166666, 45833333, -1, -1, 123820443, 2177083]

theorem cell141Coefficient_decode (i : Fin 11) :
    signedAt cell141Coeff i = cell141CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell141Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell141Coeff i : ℝ)/10^8 ≤
      cell141Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9610486/10^7) (9622083/10^7) i := by
  simp only [cell141Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell141Parameters 13
    9610486 9622083 cell141CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell141Certificate : CellCertificate ⟨13, by decide⟩ ⟨141, by decide⟩ where
  parameters := cell141Parameters
  coeff := cell141Coeff
  data := cell141Rows
  rows := 216
  parameters_valid := cell141Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell141Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell141Coefficient_bound hm hQ i


def cell142CoefficientIntegers : Fin 11 → ℤ := ![-799698768, 74931199, 61775030, -214851728, 639680022, 54166666, 45833333, -1, -1, 123894228, 2177083]

theorem cell142Coefficient_decode (i : Fin 11) :
    signedAt cell142Coeff i = cell142CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell142Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell142Coeff i : ℝ)/10^8 ≤
      cell142Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9622083/10^7) (9633681/10^7) i := by
  simp only [cell142Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell142Parameters 13
    9622083 9633681 cell142CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell142Certificate : CellCertificate ⟨13, by decide⟩ ⟨142, by decide⟩ where
  parameters := cell142Parameters
  coeff := cell142Coeff
  data := cell142Rows
  rows := 206
  parameters_valid := cell142Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell142Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell142Coefficient_bound hm hQ i


def cell143CoefficientIntegers : Fin 11 → ℤ := ![-799687411, 79028899, 61775030, -217586882, 640451062, 54166666, 45833333, -1, -1, 123968012, 2864583]

theorem cell143Coefficient_decode (i : Fin 11) :
    signedAt cell143Coeff i = cell143CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell143Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell143Coeff i : ℝ)/10^8 ≤
      cell143Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9633681/10^7) (9645278/10^7) i := by
  simp only [cell143Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell143Parameters 13
    9633681 9645278 cell143CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell143Certificate : CellCertificate ⟨13, by decide⟩ ⟨143, by decide⟩ where
  parameters := cell143Parameters
  coeff := cell143Coeff
  data := cell143Rows
  rows := 200
  parameters_valid := cell143Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell143Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell143Coefficient_bound hm hQ i


def cell144CoefficientIntegers : Fin 11 → ℤ := ![-799683038, 82298299, 61775030, -148177420, 420398701, 54166666, 45833333, 31, -17, 51555472, 31482645]

theorem cell144Coefficient_decode (i : Fin 11) :
    signedAt cell144Coeff i = cell144CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell144Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell144Coeff i : ℝ)/10^8 ≤
      cell144Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9645278/10^7) (9656875/10^7) i := by
  simp only [cell144Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell144Parameters 13
    9645278 9656875 cell144CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell144Certificate : CellCertificate ⟨13, by decide⟩ ⟨144, by decide⟩ where
  parameters := cell144Parameters
  coeff := cell144Coeff
  data := cell144Rows
  rows := 324
  parameters_valid := cell144Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell144Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell144Coefficient_bound hm hQ i


def cell145CoefficientIntegers : Fin 11 → ℤ := ![-799669189, 82329499, 61775030, -148182540, 420761631, 54166666, 45833333, 31, -17, 51539380, 31501095]

theorem cell145Coefficient_decode (i : Fin 11) :
    signedAt cell145Coeff i = cell145CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell145Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell145Coeff i : ℝ)/10^8 ≤
      cell145Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9656875/10^7) (9668472/10^7) i := by
  simp only [cell145Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell145Parameters 13
    9656875 9668472 cell145CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell145Certificate : CellCertificate ⟨13, by decide⟩ ⟨145, by decide⟩ where
  parameters := cell145Parameters
  coeff := cell145Coeff
  data := cell145Rows
  rows := 307
  parameters_valid := cell145Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell145Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell145Coefficient_bound hm hQ i


def cell146CoefficientIntegers : Fin 11 → ℤ := ![-799654152, 83749299, 61775030, -153434135, 434597623, 54166666, 45833333, 31, -17, 55940578, 29777620]

theorem cell146Coefficient_decode (i : Fin 11) :
    signedAt cell146Coeff i = cell146CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell146Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell146Coeff i : ℝ)/10^8 ≤
      cell146Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9668472/10^7) (9680069/10^7) i := by
  simp only [cell146Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell146Parameters 13
    9668472 9680069 cell146CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell146Certificate : CellCertificate ⟨13, by decide⟩ ⟨146, by decide⟩ where
  parameters := cell146Parameters
  coeff := cell146Coeff
  data := cell146Rows
  rows := 288
  parameters_valid := cell146Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell146Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell146Coefficient_bound hm hQ i


def cell147CoefficientIntegers : Fin 11 → ℤ := ![-799639394, 83782499, 61775030, -153442678, 434974771, 54166666, 45833333, 31, -17, 55926530, 29796233]

theorem cell147Coefficient_decode (i : Fin 11) :
    signedAt cell147Coeff i = cell147CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell147Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell147Coeff i : ℝ)/10^8 ≤
      cell147Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9680069/10^7) (9691667/10^7) i := by
  simp only [cell147Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell147Parameters 13
    9680069 9691667 cell147CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell147Certificate : CellCertificate ⟨13, by decide⟩ ⟨147, by decide⟩ where
  parameters := cell147Parameters
  coeff := cell147Coeff
  data := cell147Rows
  rows := 271
  parameters_valid := cell147Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell147Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell147Coefficient_bound hm hQ i


def cell148CoefficientIntegers : Fin 11 → ℤ := ![-799624770, 83815599, 61775030, -153451172, 435351813, 54166666, 45833333, 31, -17, 55912546, 29814820]

theorem cell148Coefficient_decode (i : Fin 11) :
    signedAt cell148Coeff i = cell148CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell148Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell148Coeff i : ℝ)/10^8 ≤
      cell148Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9691667/10^7) (9703264/10^7) i := by
  simp only [cell148Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell148Parameters 13
    9691667 9703264 cell148CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell148Certificate : CellCertificate ⟨13, by decide⟩ ⟨148, by decide⟩ where
  parameters := cell148Parameters
  coeff := cell148Coeff
  data := cell148Rows
  rows := 259
  parameters_valid := cell148Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell148Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell148Coefficient_bound hm hQ i


def cell149CoefficientIntegers : Fin 11 → ℤ := ![-799609860, 84212499, 61775030, -154780794, 439101902, 54166666, 45833333, 31, -17, 57002507, 29398833]

theorem cell149Coefficient_decode (i : Fin 11) :
    signedAt cell149Coeff i = cell149CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell149Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell149Coeff i : ℝ)/10^8 ≤
      cell149Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9703264/10^7) (9714861/10^7) i := by
  simp only [cell149Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell149Parameters 13
    9703264 9714861 cell149CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell149Certificate : CellCertificate ⟨13, by decide⟩ ⟨149, by decide⟩ where
  parameters := cell149Parameters
  coeff := cell149Coeff
  data := cell149Rows
  rows := 243
  parameters_valid := cell149Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell149Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell149Coefficient_bound hm hQ i


def cell150CoefficientIntegers : Fin 11 → ℤ := ![-799595144, 84246599, 61775030, -154791950, 439486807, 54166666, 45833333, 31, -17, 56990560, 29416833]

theorem cell150Coefficient_decode (i : Fin 11) :
    signedAt cell150Coeff i = cell150CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell150Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell150Coeff i : ℝ)/10^8 ≤
      cell150Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9714861/10^7) (9726458/10^7) i := by
  simp only [cell150Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell150Parameters 13
    9714861 9726458 cell150CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell150Certificate : CellCertificate ⟨13, by decide⟩ ⟨150, by decide⟩ where
  parameters := cell150Parameters
  coeff := cell150Coeff
  data := cell150Rows
  rows := 235
  parameters_valid := cell150Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell150Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell150Coefficient_bound hm hQ i


def cell151CoefficientIntegers : Fin 11 → ℤ := ![-799580558, 84280699, 61775030, -154803036, 439871476, 54166666, 45833333, 31, -17, 56978589, 29434820]

theorem cell151Coefficient_decode (i : Fin 11) :
    signedAt cell151Coeff i = cell151CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell151Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell151Coeff i : ℝ)/10^8 ≤
      cell151Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9726458/10^7) (9738056/10^7) i := by
  simp only [cell151Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell151Parameters 13
    9726458 9738056 cell151CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell151Certificate : CellCertificate ⟨13, by decide⟩ ⟨151, by decide⟩ where
  parameters := cell151Parameters
  coeff := cell151Coeff
  data := cell151Rows
  rows := 228
  parameters_valid := cell151Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell151Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell151Coefficient_bound hm hQ i


def cell152CoefficientIntegers : Fin 11 → ℤ := ![-799564204, 86355899, 61775030, -161887303, 458178943, 54166666, 45833333, 31, -17, 62821574, 27152158]

theorem cell152Coefficient_decode (i : Fin 11) :
    signedAt cell152Coeff i = cell152CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell152Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell152Coeff i : ℝ)/10^8 ≤
      cell152Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9738056/10^7) (9749653/10^7) i := by
  simp only [cell152Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell152Parameters 13
    9738056 9749653 cell152CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell152Certificate : CellCertificate ⟨13, by decide⟩ ⟨152, by decide⟩ where
  parameters := cell152Parameters
  coeff := cell152Coeff
  data := cell152Rows
  rows := 220
  parameters_valid := cell152Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell152Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell152Coefficient_bound hm hQ i


def cell153CoefficientIntegers : Fin 11 → ℤ := ![-799548221, 86392699, 61775030, -161903089, 458582728, 54166666, 45833333, 31, -17, 62812452, 27170345]

theorem cell153Coefficient_decode (i : Fin 11) :
    signedAt cell153Coeff i = cell153CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell153Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell153Coeff i : ℝ)/10^8 ≤
      cell153Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9749653/10^7) (9761250/10^7) i := by
  simp only [cell153Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell153Parameters 13
    9749653 9761250 cell153CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell153Certificate : CellCertificate ⟨13, by decide⟩ ⟨153, by decide⟩ where
  parameters := cell153Parameters
  coeff := cell153Coeff
  data := cell153Rows
  rows := 214
  parameters_valid := cell153Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell153Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell153Coefficient_bound hm hQ i


def cell154CoefficientIntegers : Fin 11 → ℤ := ![-799531505, 88963299, 61775030, -170181458, 477110279, 54166666, 45833333, 31, -17, 69532846, 24867608]

theorem cell154Coefficient_decode (i : Fin 11) :
    signedAt cell154Coeff i = cell154CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell154Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell154Coeff i : ℝ)/10^8 ≤
      cell154Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9761250/10^7) (9772847/10^7) i := by
  simp only [cell154Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell154Parameters 13
    9761250 9772847 cell154CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell154Certificate : CellCertificate ⟨13, by decide⟩ ⟨154, by decide⟩ where
  parameters := cell154Parameters
  coeff := cell154Coeff
  data := cell154Rows
  rows := 204
  parameters_valid := cell154Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell154Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell154Coefficient_bound hm hQ i


def cell155CoefficientIntegers : Fin 11 → ℤ := ![-799513127, 88988599, 61775030, -170165348, 477576262, 54166666, 45833333, 31, -17, 69499587, 24880508]

theorem cell155Coefficient_decode (i : Fin 11) :
    signedAt cell155Coeff i = cell155CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell155Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell155Coeff i : ℝ)/10^8 ≤
      cell155Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9772847/10^7) (9784444/10^7) i := by
  simp only [cell155Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell155Parameters 13
    9772847 9784444 cell155CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell155Certificate : CellCertificate ⟨13, by decide⟩ ⟨155, by decide⟩ where
  parameters := cell155Parameters
  coeff := cell155Coeff
  data := cell155Rows
  rows := 197
  parameters_valid := cell155Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell155Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell155Coefficient_bound hm hQ i


def cell156CoefficientIntegers : Fin 11 → ℤ := ![-799494957, 89013999, 61775030, -170149268, 478042005, 54166666, 45833333, 31, -17, 69466328, 24893408]

theorem cell156Coefficient_decode (i : Fin 11) :
    signedAt cell156Coeff i = cell156CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell156Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell156Coeff i : ℝ)/10^8 ≤
      cell156Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9784444/10^7) (9796042/10^7) i := by
  simp only [cell156Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell156Parameters 13
    9784444 9796042 cell156CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell156Certificate : CellCertificate ⟨13, by decide⟩ ⟨156, by decide⟩ where
  parameters := cell156Parameters
  coeff := cell156Coeff
  data := cell156Rows
  rows := 193
  parameters_valid := cell156Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell156Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell156Coefficient_bound hm hQ i


def cell157CoefficientIntegers : Fin 11 → ℤ := ![-799475567, 91267499, 61775030, -177237103, 496057068, 54166666, 45833333, 31, -17, 75206605, 22666945]

theorem cell157Coefficient_decode (i : Fin 11) :
    signedAt cell157Coeff i = cell157CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell157Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell157Coeff i : ℝ)/10^8 ≤
      cell157Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9796042/10^7) (9807639/10^7) i := by
  simp only [cell157Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell157Parameters 13
    9796042 9807639 cell157CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell157Certificate : CellCertificate ⟨13, by decide⟩ ⟨157, by decide⟩ where
  parameters := cell157Parameters
  coeff := cell157Coeff
  data := cell157Rows
  rows := 190
  parameters_valid := cell157Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell157Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell157Coefficient_bound hm hQ i


def cell158CoefficientIntegers : Fin 11 → ℤ := ![-799466647, 99017799, 61775030, -195004544, 535138129, 54166666, 45833333, 31, -17, 87855539, 23444316]

theorem cell158Coefficient_decode (i : Fin 11) :
    signedAt cell158Coeff i = cell158CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell158Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell158Coeff i : ℝ)/10^8 ≤
      cell158Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9807639/10^7) (9819236/10^7) i := by
  simp only [cell158Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell158Parameters 13
    9807639 9819236 cell158CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell158Certificate : CellCertificate ⟨13, by decide⟩ ⟨158, by decide⟩ where
  parameters := cell158Parameters
  coeff := cell158Coeff
  data := cell158Rows
  rows := 182
  parameters_valid := cell158Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell158Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell158Coefficient_bound hm hQ i


def cell159CoefficientIntegers : Fin 11 → ℤ := ![-799442750, 99407899, 61775030, -191294513, 523459838, 54166666, 45833333, 31, -17, 83814943, 25513036]

theorem cell159Coefficient_decode (i : Fin 11) :
    signedAt cell159Coeff i = cell159CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell159Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell159Coeff i : ℝ)/10^8 ≤
      cell159Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9819236/10^7) (9830833/10^7) i := by
  simp only [cell159Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell159Parameters 13
    9819236 9830833 cell159CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell159Certificate : CellCertificate ⟨13, by decide⟩ ⟨159, by decide⟩ where
  parameters := cell159Parameters
  coeff := cell159Coeff
  data := cell159Rows
  rows := 185
  parameters_valid := cell159Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell159Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell159Coefficient_bound hm hQ i


def cell160CoefficientIntegers : Fin 11 → ℤ := ![-799417268, 99441299, 61775030, -191288433, 523991165, 54166666, 45833333, 31, -17, 83786454, 25527622]

theorem cell160Coefficient_decode (i : Fin 11) :
    signedAt cell160Coeff i = cell160CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell160Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell160Coeff i : ℝ)/10^8 ≤
      cell160Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9830833/10^7) (9842431/10^7) i := by
  simp only [cell160Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell160Parameters 13
    9830833 9842431 cell160CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell160Certificate : CellCertificate ⟨13, by decide⟩ ⟨160, by decide⟩ where
  parameters := cell160Parameters
  coeff := cell160Coeff
  data := cell160Rows
  rows := 178
  parameters_valid := cell160Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell160Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell160Coefficient_bound hm hQ i


def cell161CoefficientIntegers : Fin 11 → ℤ := ![-799391870, 99474599, 61775030, -191282386, 524522340, 54166666, 45833333, 31, -17, 83757965, 25542208]

theorem cell161Coefficient_decode (i : Fin 11) :
    signedAt cell161Coeff i = cell161CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell161Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell161Coeff i : ℝ)/10^8 ≤
      cell161Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9842431/10^7) (9854028/10^7) i := by
  simp only [cell161Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell161Parameters 13
    9842431 9854028 cell161CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell161Certificate : CellCertificate ⟨13, by decide⟩ ⟨161, by decide⟩ where
  parameters := cell161Parameters
  coeff := cell161Coeff
  data := cell161Rows
  rows := 171
  parameters_valid := cell161Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell161Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell161Coefficient_bound hm hQ i


def cell162CoefficientIntegers : Fin 11 → ℤ := ![-799366504, 99524699, 61775030, -191318651, 525021823, 54166666, 45833333, 31, -17, 83760612, 25562058]

theorem cell162Coefficient_decode (i : Fin 11) :
    signedAt cell162Coeff i = cell162CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell162Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell162Coeff i : ℝ)/10^8 ≤
      cell162Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9854028/10^7) (9865625/10^7) i := by
  simp only [cell162Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell162Parameters 13
    9854028 9865625 cell162CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell162Certificate : CellCertificate ⟨13, by decide⟩ ⟨162, by decide⟩ where
  parameters := cell162Parameters
  coeff := cell162Coeff
  data := cell162Rows
  rows := 167
  parameters_valid := cell162Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell162Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell162Coefficient_bound hm hQ i


def cell163CoefficientIntegers : Fin 11 → ℤ := ![-799341188, 99577899, 61775030, -191362630, 525515502, 54166666, 45833333, 32, -17, 83768918, 25582831]

theorem cell163Coefficient_decode (i : Fin 11) :
    signedAt cell163Coeff i = cell163CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell163Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell163Coeff i : ℝ)/10^8 ≤
      cell163Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9865625/10^7) (9877222/10^7) i := by
  simp only [cell163Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell163Parameters 13
    9865625 9877222 cell163CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell163Certificate : CellCertificate ⟨13, by decide⟩ ⟨163, by decide⟩ where
  parameters := cell163Parameters
  coeff := cell163Coeff
  data := cell163Rows
  rows := 162
  parameters_valid := cell163Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell163Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell163Coefficient_bound hm hQ i


def cell164CoefficientIntegers : Fin 11 → ℤ := ![-496707445, 226033299, 61775030, -494550930, 269671865, 54166666, 45833333, -1, -1, 0, 68424966]

theorem cell164Coefficient_decode (i : Fin 11) :
    signedAt cell164Coeff i = cell164CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell164Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell164Coeff i : ℝ)/10^8 ≤
      cell164Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9877222/10^7) (9888819/10^7) i := by
  simp only [cell164Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell164Parameters 13
    9877222 9888819 cell164CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell164Certificate : CellCertificate ⟨13, by decide⟩ ⟨164, by decide⟩ where
  parameters := cell164Parameters
  coeff := cell164Coeff
  data := cell164Rows
  rows := 60
  parameters_valid := cell164Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell164Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell164Coefficient_bound hm hQ i


def cell165CoefficientIntegers : Fin 11 → ℤ := ![-487052553, 226033299, 61775030, -503837146, 269988491, 54166666, 45833333, -1, -1, 0, 68424966]

theorem cell165Coefficient_decode (i : Fin 11) :
    signedAt cell165Coeff i = cell165CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell165Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell165Coeff i : ℝ)/10^8 ≤
      cell165Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9888819/10^7) (9900417/10^7) i := by
  simp only [cell165Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell165Parameters 13
    9888819 9900417 cell165CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell165Certificate : CellCertificate ⟨13, by decide⟩ ⟨165, by decide⟩ where
  parameters := cell165Parameters
  coeff := cell165Coeff
  data := cell165Rows
  rows := 42
  parameters_valid := cell165Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell165Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell165Coefficient_bound hm hQ i


def cell166CoefficientIntegers : Fin 11 → ℤ := ![-415970033, 226033299, 61775030, -573932462, 270305145, 54166666, 45833333, -1, -1, 0, 51837095]

theorem cell166Coefficient_decode (i : Fin 11) :
    signedAt cell166Coeff i = cell166CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell166Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell166Coeff i : ℝ)/10^8 ≤
      cell166Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9900417/10^7) (9912014/10^7) i := by
  simp only [cell166Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell166Parameters 13
    9900417 9912014 cell166CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell166Certificate : CellCertificate ⟨13, by decide⟩ ⟨166, by decide⟩ where
  parameters := cell166Parameters
  coeff := cell166Coeff
  data := cell166Rows
  rows := 29
  parameters_valid := cell166Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell166Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell166Coefficient_bound hm hQ i


def cell167CoefficientIntegers : Fin 11 → ℤ := ![-374876153, 226033299, 61775030, -614822374, 270621771, 54166666, 45833333, -1, -1, 0, 51837095]

theorem cell167Coefficient_decode (i : Fin 11) :
    signedAt cell167Coeff i = cell167CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell167Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell167Coeff i : ℝ)/10^8 ≤
      cell167Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9912014/10^7) (9923611/10^7) i := by
  simp only [cell167Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell167Parameters 13
    9912014 9923611 cell167CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell167Certificate : CellCertificate ⟨13, by decide⟩ ⟨167, by decide⟩ where
  parameters := cell167Parameters
  coeff := cell167Coeff
  data := cell167Rows
  rows := 25
  parameters_valid := cell167Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell167Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell167Coefficient_bound hm hQ i


def cell168CoefficientIntegers : Fin 11 → ℤ := ![-332770909, 226033299, 61775030, -656635986, 270938396, 54166666, 45833333, -1, -1, 0, 51837095]

theorem cell168Coefficient_decode (i : Fin 11) :
    signedAt cell168Coeff i = cell168CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell168Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell168Coeff i : ℝ)/10^8 ≤
      cell168Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9923611/10^7) (9935208/10^7) i := by
  simp only [cell168Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell168Parameters 13
    9923611 9935208 cell168CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell168Certificate : CellCertificate ⟨13, by decide⟩ ⟨168, by decide⟩ where
  parameters := cell168Parameters
  coeff := cell168Coeff
  data := cell168Rows
  rows := 23
  parameters_valid := cell168Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell168Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell168Coefficient_bound hm hQ i


def cell169CoefficientIntegers : Fin 11 → ℤ := ![-222712009, 226033299, 61775030, -766060203, 271255022, 54166666, 45833333, -1, -1, 0, 39396192]

theorem cell169Coefficient_decode (i : Fin 11) :
    signedAt cell169Coeff i = cell169CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell169Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell169Coeff i : ℝ)/10^8 ≤
      cell169Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9935208/10^7) (9946806/10^7) i := by
  simp only [cell169Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell169Parameters 13
    9935208 9946806 cell169CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell169Certificate : CellCertificate ⟨13, by decide⟩ ⟨169, by decide⟩ where
  parameters := cell169Parameters
  coeff := cell169Coeff
  data := cell169Rows
  rows := 17
  parameters_valid := cell169Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell169Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell169Coefficient_bound hm hQ i


def cell170CoefficientIntegers : Fin 11 → ℤ := ![-152180816, 226033299, 61775030, -836178119, 271571676, 54166666, 45833333, -1, -1, 0, 39396192]

theorem cell170Coefficient_decode (i : Fin 11) :
    signedAt cell170Coeff i = cell170CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell170Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell170Coeff i : ℝ)/10^8 ≤
      cell170Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9946806/10^7) (9958403/10^7) i := by
  simp only [cell170Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell170Parameters 13
    9946806 9958403 cell170CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell170Certificate : CellCertificate ⟨13, by decide⟩ ⟨170, by decide⟩ where
  parameters := cell170Parameters
  coeff := cell170Coeff
  data := cell170Rows
  rows := 16
  parameters_valid := cell170Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell170Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell170Coefficient_bound hm hQ i


def cell171CoefficientIntegers : Fin 11 → ℤ := ![-59515858, 226033299, 61775030, -928359131, 271888302, 54166666, 45833333, -1, -1, 0, 39396192]

theorem cell171Coefficient_decode (i : Fin 11) :
    signedAt cell171Coeff i = cell171CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell171Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell171Coeff i : ℝ)/10^8 ≤
      cell171Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9958403/10^7) (9970000/10^7) i := by
  simp only [cell171Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell171Parameters 13
    9958403 9970000 cell171CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell171Certificate : CellCertificate ⟨13, by decide⟩ ⟨171, by decide⟩ where
  parameters := cell171Parameters
  coeff := cell171Coeff
  data := cell171Rows
  rows := 15
  parameters_valid := cell171Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell171Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell171Coefficient_bound hm hQ i


def cell172CoefficientIntegers : Fin 11 → ℤ := ![150644589, 226033299, 61775030, -1137675718, 272204927, 54166666, 45833333, -1, -1, 0, 26955289]

theorem cell172Coefficient_decode (i : Fin 11) :
    signedAt cell172Coeff i = cell172CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem cell172Coefficient_bound {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt cell172Coeff i : ℝ)/10^8 ≤
      cell172Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) (13/24) (9970000/10^7) (10000000/10^7) i := by
  simp only [cell172Coefficient_decode]
  have h := coefficient_bound_of_integer_checks cell172Parameters 13
    9970000 10000000 cell172CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def cell172Certificate : CellCertificate ⟨13, by decide⟩ ⟨172, by decide⟩ where
  parameters := cell172Parameters
  coeff := cell172Coeff
  data := cell172Rows
  rows := 12
  parameters_valid := cell172Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using cell172Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using cell172Coefficient_bound hm hQ i


noncomputable def certificates : (cell : Fin 173) → CellCertificate ⟨13, by decide⟩ cell :=
  (Fin.cases cell000Certificate (Fin.cases cell001Certificate (Fin.cases cell002Certificate (Fin.cases cell003Certificate (Fin.cases cell004Certificate (Fin.cases cell005Certificate (Fin.cases cell006Certificate (Fin.cases cell007Certificate (Fin.cases cell008Certificate (Fin.cases cell009Certificate (Fin.cases cell010Certificate (Fin.cases cell011Certificate (Fin.cases cell012Certificate (Fin.cases cell013Certificate (Fin.cases cell014Certificate (Fin.cases cell015Certificate (Fin.cases cell016Certificate (Fin.cases cell017Certificate (Fin.cases cell018Certificate (Fin.cases cell019Certificate (Fin.cases cell020Certificate (Fin.cases cell021Certificate (Fin.cases cell022Certificate (Fin.cases cell023Certificate (Fin.cases cell024Certificate (Fin.cases cell025Certificate (Fin.cases cell026Certificate (Fin.cases cell027Certificate (Fin.cases cell028Certificate (Fin.cases cell029Certificate (Fin.cases cell030Certificate (Fin.cases cell031Certificate (Fin.cases cell032Certificate (Fin.cases cell033Certificate (Fin.cases cell034Certificate (Fin.cases cell035Certificate (Fin.cases cell036Certificate (Fin.cases cell037Certificate (Fin.cases cell038Certificate (Fin.cases cell039Certificate (Fin.cases cell040Certificate (Fin.cases cell041Certificate (Fin.cases cell042Certificate (Fin.cases cell043Certificate (Fin.cases cell044Certificate (Fin.cases cell045Certificate (Fin.cases cell046Certificate (Fin.cases cell047Certificate (Fin.cases cell048Certificate (Fin.cases cell049Certificate (Fin.cases cell050Certificate (Fin.cases cell051Certificate (Fin.cases cell052Certificate (Fin.cases cell053Certificate (Fin.cases cell054Certificate (Fin.cases cell055Certificate (Fin.cases cell056Certificate (Fin.cases cell057Certificate (Fin.cases cell058Certificate (Fin.cases cell059Certificate (Fin.cases cell060Certificate (Fin.cases cell061Certificate (Fin.cases cell062Certificate (Fin.cases cell063Certificate (Fin.cases cell064Certificate (Fin.cases cell065Certificate (Fin.cases cell066Certificate (Fin.cases cell067Certificate (Fin.cases cell068Certificate (Fin.cases cell069Certificate (Fin.cases cell070Certificate (Fin.cases cell071Certificate (Fin.cases cell072Certificate (Fin.cases cell073Certificate (Fin.cases cell074Certificate (Fin.cases cell075Certificate (Fin.cases cell076Certificate (Fin.cases cell077Certificate (Fin.cases cell078Certificate (Fin.cases cell079Certificate (Fin.cases cell080Certificate (Fin.cases cell081Certificate (Fin.cases cell082Certificate (Fin.cases cell083Certificate (Fin.cases cell084Certificate (Fin.cases cell085Certificate (Fin.cases cell086Certificate (Fin.cases cell087Certificate (Fin.cases cell088Certificate (Fin.cases cell089Certificate (Fin.cases cell090Certificate (Fin.cases cell091Certificate (Fin.cases cell092Certificate (Fin.cases cell093Certificate (Fin.cases cell094Certificate (Fin.cases cell095Certificate (Fin.cases cell096Certificate (Fin.cases cell097Certificate (Fin.cases cell098Certificate (Fin.cases cell099Certificate (Fin.cases cell100Certificate (Fin.cases cell101Certificate (Fin.cases cell102Certificate (Fin.cases cell103Certificate (Fin.cases cell104Certificate (Fin.cases cell105Certificate (Fin.cases cell106Certificate (Fin.cases cell107Certificate (Fin.cases cell108Certificate (Fin.cases cell109Certificate (Fin.cases cell110Certificate (Fin.cases cell111Certificate (Fin.cases cell112Certificate (Fin.cases cell113Certificate (Fin.cases cell114Certificate (Fin.cases cell115Certificate (Fin.cases cell116Certificate (Fin.cases cell117Certificate (Fin.cases cell118Certificate (Fin.cases cell119Certificate (Fin.cases cell120Certificate (Fin.cases cell121Certificate (Fin.cases cell122Certificate (Fin.cases cell123Certificate (Fin.cases cell124Certificate (Fin.cases cell125Certificate (Fin.cases cell126Certificate (Fin.cases cell127Certificate (Fin.cases cell128Certificate (Fin.cases cell129Certificate (Fin.cases cell130Certificate (Fin.cases cell131Certificate (Fin.cases cell132Certificate (Fin.cases cell133Certificate (Fin.cases cell134Certificate (Fin.cases cell135Certificate (Fin.cases cell136Certificate (Fin.cases cell137Certificate (Fin.cases cell138Certificate (Fin.cases cell139Certificate (Fin.cases cell140Certificate (Fin.cases cell141Certificate (Fin.cases cell142Certificate (Fin.cases cell143Certificate (Fin.cases cell144Certificate (Fin.cases cell145Certificate (Fin.cases cell146Certificate (Fin.cases cell147Certificate (Fin.cases cell148Certificate (Fin.cases cell149Certificate (Fin.cases cell150Certificate (Fin.cases cell151Certificate (Fin.cases cell152Certificate (Fin.cases cell153Certificate (Fin.cases cell154Certificate (Fin.cases cell155Certificate (Fin.cases cell156Certificate (Fin.cases cell157Certificate (Fin.cases cell158Certificate (Fin.cases cell159Certificate (Fin.cases cell160Certificate (Fin.cases cell161Certificate (Fin.cases cell162Certificate (Fin.cases cell163Certificate (Fin.cases cell164Certificate (Fin.cases cell165Certificate (Fin.cases cell166Certificate (Fin.cases cell167Certificate (Fin.cases cell168Certificate (Fin.cases cell169Certificate (Fin.cases cell170Certificate (Fin.cases cell171Certificate (Fin.cases cell172Certificate (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Frankl.Certificate.Rank13
