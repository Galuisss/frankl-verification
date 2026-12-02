import Frankl.CertificateNodes.Row07

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_09_00 :
    Real.log 2 * nodeT 9 * nodeT 0 ≤
      Real.binEntropy (nodeX 9 * nodeX 0 + nodeF 9 * nodeF 0) := by
  have h : 0 ≤ nodeX 9 * nodeX 0 + nodeF 9 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 9 * nodeX 0 + nodeF 9 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_09_01 :
    Real.log 2 * nodeT 9 * nodeT 1 ≤
      Real.binEntropy (nodeX 9 * nodeX 1 + nodeF 9 * nodeF 1) := by
  have hp : Real.log ((9/800 : ℚ) : ℝ) ≤ ((-560923393791/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((791/800 : ℚ) : ℝ) ≤ ((-11313759897/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/800 : ℚ)) (a := (-560923393791/125000000000 : ℚ))
      (b := (-11313759897/1000000000000 : ℚ)) (t := (199492746049/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_02 :
    Real.log 2 * nodeT 9 * nodeT 2 ≤
      Real.binEntropy (nodeX 9 * nodeX 2 + nodeF 9 * nodeF 2) := by
  have hp : Real.log ((9/400 : ℚ) : ℝ) ≤ ((-474279996221/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391/400 : ℚ) : ℝ) ≤ ((-22756987119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/400 : ℚ)) (a := (-474279996221/125000000000 : ℚ))
      (b := (-22756987119/1000000000000 : ℚ)) (t := (112859924869/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_03 :
    Real.log 2 * nodeT 9 * nodeT 3 ≤
      Real.binEntropy (nodeX 9 * nodeX 3 + nodeF 9 * nodeF 3) := by
  have hp : Real.log ((27/800 : ℚ) : ℝ) ≤ ((-169438743083/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((773/800 : ℚ) : ℝ) ≤ ((-34332679077/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/800 : ℚ)) (a := (-169438743083/50000000000 : ℚ))
      (b := (-34332679077/1000000000000 : ℚ)) (t := (2021968017899/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_04 :
    Real.log 2 * nodeT 9 * nodeT 4 ≤
      Real.binEntropy (nodeX 9 * nodeX 4 + nodeF 9 * nodeF 4) := by
  have hp : Real.log ((9/200 : ℚ) : ℝ) ≤ ((-387636598651/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191/200 : ℚ) : ℝ) ≤ ((-23021969249/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/200 : ℚ)) (a := (-387636598651/125000000000 : ℚ))
      (b := (-23021969249/500000000000 : ℚ)) (t := (12747016377049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_05 :
    Real.log 2 * nodeT 9 * nodeT 5 ≤
      Real.binEntropy (nodeX 9 * nodeX 5 + nodeF 9 * nodeF 5) := by
  have hp : Real.log ((9/160 : ℚ) : ℝ) ≤ ((-1438974618947/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((151/160 : ℚ) : ℝ) ≤ ((-11578795683/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/160 : ℚ)) (a := (-1438974618947/500000000000 : ℚ))
      (b := (-11578795683/200000000000 : ℚ)) (t := (1897672289483/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_06 :
    Real.log 2 * nodeT 9 * nodeT 6 ≤
      Real.binEntropy (nodeX 9 * nodeX 6 + nodeF 9 * nodeF 6) := by
  have hp : Real.log ((27/400 : ℚ) : ℝ) ≤ ((-26956276811/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373/400 : ℚ) : ℝ) ≤ ((-69886127461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/400 : ℚ)) (a := (-26956276811/10000000000 : ℚ))
      (b := (-69886127461/1000000000000 : ℚ)) (t := (8720108639123/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_07 :
    Real.log 2 * nodeT 9 * nodeT 7 ≤
      Real.binEntropy (nodeX 9 * nodeX 7 + nodeF 9 * nodeF 7) := by
  have hp : Real.log ((63/800 : ℚ) : ℝ) ≤ ((-2541477001273/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((737/800 : ℚ) : ℝ) ≤ ((-3280953419/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/800 : ℚ)) (a := (-2541477001273/1000000000000 : ℚ))
      (b := (-3280953419/40000000000 : ℚ)) (t := (19540859828431/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_08 :
    Real.log 2 * nodeT 9 * nodeT 8 ≤
      Real.binEntropy (nodeX 9 * nodeX 8 + nodeF 9 * nodeF 8) := by
  have hp : Real.log ((9/100 : ℚ) : ℝ) ≤ ((-300993201081/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91/100 : ℚ) : ℝ) ≤ ((-23577669867/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/100 : ℚ)) (a := (-300993201081/125000000000 : ℚ))
      (b := (-23577669867/250000000000 : ℚ)) (t := (21413674327987/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_09_09 :
    Real.log 2 * nodeT 9 * nodeT 9 ≤
      Real.binEntropy (nodeX 9 * nodeX 9 + nodeF 9 * nodeF 9) := by
  have hp : Real.log ((81/800 : ℚ) : ℝ) ≤ ((-35783790203/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((719/800 : ℚ) : ℝ) ≤ ((-106750369943/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81/800 : ℚ)) (a := (-35783790203/15625000000 : ℚ))
      (b := (-106750369943/1000000000000 : ℚ)) (t := (45951871845961/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_09 (j : ℕ) (hj : j ≤ 9) :
    Real.log 2 * nodeT 9 * nodeT j ≤
      Real.binEntropy (nodeX 9 * nodeX j + nodeF 9 * nodeF j) := by
  interval_cases j
  · exact pair_09_00
  · exact pair_09_01
  · exact pair_09_02
  · exact pair_09_03
  · exact pair_09_04
  · exact pair_09_05
  · exact pair_09_06
  · exact pair_09_07
  · exact pair_09_08
  · exact pair_09_09

end Frankl.Certificate
