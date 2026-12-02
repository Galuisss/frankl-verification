import Frankl.CertificateCoefficientData
import Frankl.CertificateMembership.Rank23
import Frankl.CertificateMembership.Rank24

set_option maxRecDepth 100000
namespace Frankl.Certificate

theorem certificateCatalogue_membership (rank : Fin 25) (cell : Fin 173) {row : ℕ}
    (hr : row ∈ packedRecords 768 (certificateCatalogue rank cell).rows
      (certificateCatalogue rank cell).data) :
    ∃ i : Fin 26161, row = coarseRecord i := by
  fin_cases rank
  · exact Rank00.certificates_membership cell hr
  · exact Rank01.certificates_membership cell hr
  · exact Rank02.certificates_membership cell hr
  · exact Rank03.certificates_membership cell hr
  · exact Rank04.certificates_membership cell hr
  · exact Rank05.certificates_membership cell hr
  · exact Rank06.certificates_membership cell hr
  · exact Rank07.certificates_membership cell hr
  · exact Rank08.certificates_membership cell hr
  · exact Rank09.certificates_membership cell hr
  · exact Rank10.certificates_membership cell hr
  · exact Rank11.certificates_membership cell hr
  · exact Rank12.certificates_membership cell hr
  · exact Rank13.certificates_membership cell hr
  · exact Rank14.certificates_membership cell hr
  · exact Rank15.certificates_membership cell hr
  · exact Rank16.certificates_membership cell hr
  · exact Rank17.certificates_membership cell hr
  · exact Rank18.certificates_membership cell hr
  · exact Rank19.certificates_membership cell hr
  · exact Rank20.certificates_membership cell hr
  · exact Rank21.certificates_membership cell hr
  · exact Rank22.certificates_membership cell hr
  · exact Rank23.certificates_membership cell hr
  · exact Rank24.certificates_membership cell hr

end Frankl.Certificate
