import Frankl.CertificateNodes.Row00
import Frankl.CertificateNodes.Row01
import Frankl.CertificateNodes.Row02
import Frankl.CertificateNodes.Row03
import Frankl.CertificateNodes.Row04
import Frankl.CertificateNodes.Row05
import Frankl.CertificateNodes.Row06
import Frankl.CertificateNodes.Row07
import Frankl.CertificateNodes.Row08
import Frankl.CertificateNodes.Row09
import Frankl.CertificateNodes.Row10
import Frankl.CertificateNodes.Row11
import Frankl.CertificateNodes.Row12
import Frankl.CertificateNodes.Row13
import Frankl.CertificateNodes.Row14
import Frankl.CertificateNodes.Row15
import Frankl.CertificateNodes.Row16
import Frankl.CertificateNodes.Row17
import Frankl.CertificateNodes.Row18
import Frankl.CertificateNodes.Row19
import Frankl.CertificateNodes.Row20
import Frankl.CertificateNodes.Row21
import Frankl.CertificateNodes.Row22
import Frankl.CertificateNodes.Row23
import Frankl.CertificateNodes.Row24
import Frankl.CertificateNodes.Row25
import Frankl.CertificateNodes.Row26
import Frankl.CertificateNodes.Row27
import Frankl.CertificateNodes.Row28
import Frankl.CertificateNodes.Row29
import Frankl.CertificateNodes.Row30
import Frankl.CertificateNodes.Row31
import Frankl.CertificateNodes.Row32
import Frankl.CertificateNodes.Row33
import Frankl.CertificateNodes.Row34
import Frankl.CertificateNodes.Row35
import Frankl.CertificateNodes.Row36
import Frankl.CertificateNodes.Row37
import Frankl.CertificateNodes.Row38
import Frankl.CertificateNodes.Row39
import Frankl.CertificateNodes.Row40
import Frankl.CertificateNodes.Row41
import Frankl.CertificateNodes.Row42
import Frankl.CertificateNodes.Row43
import Frankl.CertificateNodes.Row44
import Frankl.CertificateNodes.Row45
import Frankl.CertificateNodes.Row46
import Frankl.CertificateNodes.Row47
import Frankl.CertificateNodes.Row48
import Frankl.CertificateNodes.Row49
import Frankl.CertificateNodes.Row50
import Frankl.CertificateNodes.Row51
import Frankl.CertificateNodes.Row52
import Frankl.CertificateNodes.Row53
import Frankl.CertificateNodes.Row54
import Frankl.CertificateNodes.Row55
import Frankl.CertificateNodes.Row56
import Frankl.CertificateNodes.Row57
import Frankl.CertificateNodes.Row58

namespace Frankl.Certificate

/-- Every unordered pair of the manuscript's response nodes satisfies the entropy minorant. -/
theorem node_entropy (i j : ℕ) (hi : i < 59) (hj : j < 59) :
    Real.log 2 * nodeT i * nodeT j ≤
      Real.binEntropy (nodeX i * nodeX j + nodeF i * nodeF j) := by
  wlog h : j ≤ i generalizing i j
  · have hh := this j i hj hi (by omega)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  interval_cases i
  · exact row_00 j h
  · exact row_01 j h
  · exact row_02 j h
  · exact row_03 j h
  · exact row_04 j h
  · exact row_05 j h
  · exact row_06 j h
  · exact row_07 j h
  · exact row_08 j h
  · exact row_09 j h
  · exact row_10 j h
  · exact row_11 j h
  · exact row_12 j h
  · exact row_13 j h
  · exact row_14 j h
  · exact row_15 j h
  · exact row_16 j h
  · exact row_17 j h
  · exact row_18 j h
  · exact row_19 j h
  · exact row_20 j h
  · exact row_21 j h
  · exact row_22 j h
  · exact row_23 j h
  · exact row_24 j h
  · exact row_25 j h
  · exact row_26 j h
  · exact row_27 j h
  · exact row_28 j h
  · exact row_29 j h
  · exact row_30 j h
  · exact row_31 j h
  · exact row_32 j h
  · exact row_33 j h
  · exact row_34 j h
  · exact row_35 j h
  · exact row_36 j h
  · exact row_37 j h
  · exact row_38 j h
  · exact row_39 j h
  · exact row_40 j h
  · exact row_41 j h
  · exact row_42 j h
  · exact row_43 j h
  · exact row_44 j h
  · exact row_45 j h
  · exact row_46 j h
  · exact row_47 j h
  · exact row_48 j h
  · exact row_49 j h
  · exact row_50 j h
  · exact row_51 j h
  · exact row_52 j h
  · exact row_53 j h
  · exact row_54 j h
  · exact row_55 j h
  · exact row_56 j h
  · exact row_57 j h
  · exact row_58 j h

end Frankl.Certificate
