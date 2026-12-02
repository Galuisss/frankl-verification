import Frankl.CertificateCoefficientData.Rank23
import Frankl.CertificateCoefficientData.Rank24

set_option maxRecDepth 100000
namespace Frankl.Certificate
noncomputable def certificateCatalogue : (rank : Fin 25) → (cell : Fin 173) → CellCertificate rank cell :=
  (Fin.cases Rank00.certificates (Fin.cases Rank01.certificates (Fin.cases Rank02.certificates (Fin.cases Rank03.certificates (Fin.cases Rank04.certificates (Fin.cases Rank05.certificates (Fin.cases Rank06.certificates (Fin.cases Rank07.certificates (Fin.cases Rank08.certificates (Fin.cases Rank09.certificates (Fin.cases Rank10.certificates (Fin.cases Rank11.certificates (Fin.cases Rank12.certificates (Fin.cases Rank13.certificates (Fin.cases Rank14.certificates (Fin.cases Rank15.certificates (Fin.cases Rank16.certificates (Fin.cases Rank17.certificates (Fin.cases Rank18.certificates (Fin.cases Rank19.certificates (Fin.cases Rank20.certificates (Fin.cases Rank21.certificates (Fin.cases Rank22.certificates (Fin.cases Rank23.certificates (Fin.cases Rank24.certificates (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))))))))
end Frankl.Certificate
