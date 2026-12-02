import Frankl.CertificateNodes.Row08

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_10_00 :
    Real.log 2 * nodeT 10 * nodeT 0 ≤
      Real.binEntropy (nodeX 10 * nodeX 0 + nodeF 10 * nodeF 0) := by
  have h : 0 ≤ nodeX 10 * nodeX 0 + nodeF 10 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 10 * nodeX 0 + nodeF 10 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_10_01 :
    Real.log 2 * nodeT 10 * nodeT 1 ≤
      Real.binEntropy (nodeX 10 * nodeX 1 + nodeF 10 * nodeF 1) := by
  have hp : Real.log ((1/80 : ℚ) : ℝ) ≤ ((-438202663467/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79/80 : ℚ) : ℝ) ≤ ((-12578782203/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/80 : ℚ)) (a := (-438202663467/100000000000 : ℚ))
      (b := (-12578782203/1000000000000 : ℚ)) (t := (105965500593/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_02 :
    Real.log 2 * nodeT 10 * nodeT 2 ≤
      Real.binEntropy (nodeX 10 * nodeX 2 + nodeF 10 * nodeF 2) := by
  have hp : Real.log ((1/40 : ℚ) : ℝ) ≤ ((-368887945411/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39/40 : ℚ) : ℝ) ≤ ((-25317807981/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/40 : ℚ)) (a := (-368887945411/100000000000 : ℚ))
      (b := (-25317807981/1000000000000 : ℚ)) (t := (59948337333/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_03 :
    Real.log 2 * nodeT 10 * nodeT 3 ≤
      Real.binEntropy (nodeX 10 * nodeX 3 + nodeF 10 * nodeF 3) := by
  have hp : Real.log ((3/80 : ℚ) : ℝ) ≤ ((-1641707173001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((77/80 : ℚ) : ℝ) ≤ ((-38221212817/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/80 : ℚ)) (a := (-1641707173001/500000000000 : ℚ))
      (b := (-38221212817/1000000000000 : ℚ)) (t := (1074018266043/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_04 :
    Real.log 2 * nodeT 10 * nodeT 4 ≤
      Real.binEntropy (nodeX 10 * nodeX 4 + nodeF 10 * nodeF 4) := by
  have hp : Real.log ((1/20 : ℚ) : ℝ) ≤ ((-59914645471/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/20 : ℚ) : ℝ) ≤ ((-3205830899/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/20 : ℚ)) (a := (-59914645471/20000000000 : ℚ))
      (b := (-3205830899/62500000000 : ℚ)) (t := (6770892667593/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_05 :
    Real.log 2 * nodeT 10 * nodeT 5 ≤
      Real.binEntropy (nodeX 10 * nodeX 5 + nodeF 10 * nodeF 5) := by
  have hp : Real.log ((1/16 : ℚ) : ℝ) ≤ ((-693147180559/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15/16 : ℚ) : ℝ) ≤ ((-32269260567/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/16 : ℚ)) (a := (-693147180559/250000000000 : ℚ))
      (b := (-32269260567/500000000000 : ℚ)) (t := (1007995519131/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_06 :
    Real.log 2 * nodeT 10 * nodeT 6 ≤
      Real.binEntropy (nodeX 10 * nodeX 6 + nodeF 10 * nodeF 6) := by
  have hp : Real.log ((3/40 : ℚ) : ℝ) ≤ ((-1295133582721/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37/40 : ℚ) : ℝ) ≤ ((-38980770733/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/40 : ℚ)) (a := (-1295133582721/500000000000 : ℚ))
      (b := (-38980770733/500000000000 : ℚ)) (t := (4631901136611/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_07 :
    Real.log 2 * nodeT 10 * nodeT 7 ≤
      Real.binEntropy (nodeX 10 * nodeX 7 + nodeF 10 * nodeF 7) := by
  have hp : Real.log ((7/80 : ℚ) : ℝ) ≤ ((-487223297123/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73/80 : ℚ) : ℝ) ≤ ((-45783596761/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/80 : ℚ)) (a := (-487223297123/200000000000 : ℚ))
      (b := (-45783596761/500000000000 : ℚ)) (t := (10379610460767/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_08 :
    Real.log 2 * nodeT 10 * nodeT 8 ≤
      Real.binEntropy (nodeX 10 * nodeX 8 + nodeF 10 * nodeF 8) := by
  have hp : Real.log ((1/10 : ℚ) : ℝ) ≤ ((-2302585092991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9/10 : ℚ) : ℝ) ≤ ((-52680257827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/10 : ℚ)) (a := (-2302585092991/1000000000000 : ℚ))
      (b := (-52680257827/500000000000 : ℚ)) (t := (11374402150659/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_09 :
    Real.log 2 * nodeT 10 * nodeT 9 ≤
      Real.binEntropy (nodeX 10 * nodeX 9 + nodeF 10 * nodeF 9) := by
  have hp : Real.log ((9/80 : ℚ) : ℝ) ≤ ((-1092401028667/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71/80 : ℚ) : ℝ) ≤ ((-119346757629/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/80 : ℚ)) (a := (-1092401028667/500000000000 : ℚ))
      (b := (-119346757629/1000000000000 : ℚ)) (t := (24408471985977/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_10_10 :
    Real.log 2 * nodeT 10 * nodeT 10 ≤
      Real.binEntropy (nodeX 10 * nodeX 10 + nodeF 10 * nodeF 10) := by
  have hp : Real.log ((1/8 : ℚ) : ℝ) ≤ ((-519860385419/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/8 : ℚ) : ℝ) ≤ ((-133531392621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/8 : ℚ)) (a := (-519860385419/250000000000 : ℚ))
      (b := (-133531392621/1000000000000 : ℚ)) (t := (12965162914089/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_10 (j : ℕ) (hj : j ≤ 10) :
    Real.log 2 * nodeT 10 * nodeT j ≤
      Real.binEntropy (nodeX 10 * nodeX j + nodeF 10 * nodeF j) := by
  interval_cases j
  · exact pair_10_00
  · exact pair_10_01
  · exact pair_10_02
  · exact pair_10_03
  · exact pair_10_04
  · exact pair_10_05
  · exact pair_10_06
  · exact pair_10_07
  · exact pair_10_08
  · exact pair_10_09
  · exact pair_10_10

end Frankl.Certificate
