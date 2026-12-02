import Frankl.CertificateNodes.Row13

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_15_00 :
    Real.log 2 * nodeT 15 * nodeT 0 ≤
      Real.binEntropy (nodeX 15 * nodeX 0 + nodeF 15 * nodeF 0) := by
  have h : 0 ≤ nodeX 15 * nodeX 0 + nodeF 15 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 15 * nodeX 0 + nodeF 15 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_15_01 :
    Real.log 2 * nodeT 15 * nodeT 1 ≤
      Real.binEntropy (nodeX 15 * nodeX 1 + nodeF 15 * nodeF 1) := by
  have hp : Real.log ((3/160 : ℚ) : ℝ) ≤ ((-1988280763281/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157/160 : ℚ) : ℝ) ≤ ((-9464004941/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/160 : ℚ)) (a := (-1988280763281/500000000000 : ℚ))
      (b := (-9464004941/500000000000 : ℚ)) (t := (259804185501/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_02 :
    Real.log 2 * nodeT 15 * nodeT 2 ≤
      Real.binEntropy (nodeX 15 * nodeX 2 + nodeF 15 * nodeF 2) := by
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
      (b := (-38221212817/1000000000000 : ℚ)) (t := (146980185681/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_03 :
    Real.log 2 * nodeT 15 * nodeT 3 ≤
      Real.binEntropy (nodeX 15 * nodeX 3 + nodeF 15 * nodeF 3) := by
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
      (b := (-11578795683/200000000000 : ℚ)) (t := (2633257421151/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_04 :
    Real.log 2 * nodeT 15 * nodeT 4 ≤
      Real.binEntropy (nodeX 15 * nodeX 4 + nodeF 15 * nodeF 4) := by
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
      (b := (-38980770733/500000000000 : ℚ)) (t := (16600745004501/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_05 :
    Real.log 2 * nodeT 15 * nodeT 5 ≤
      Real.binEntropy (nodeX 15 * nodeX 5 + nodeF 15 * nodeF 5) := by
  have hp : Real.log ((3/32 : ℚ) : ℝ) ≤ ((-147945225883/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/32 : ℚ) : ℝ) ≤ ((-9844007281/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/32 : ℚ)) (a := (-147945225883/62500000000 : ℚ))
      (b := (-9844007281/100000000000 : ℚ)) (t := (2471384114367/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_06 :
    Real.log 2 * nodeT 15 * nodeT 6 ≤
      Real.binEntropy (nodeX 15 * nodeX 6 + nodeF 15 * nodeF 6) := by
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
      (b := (-119346757629/1000000000000 : ℚ)) (t := (11356406522727/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_07 :
    Real.log 2 * nodeT 15 * nodeT 7 ≤
      Real.binEntropy (nodeX 15 * nodeX 7 + nodeF 15 * nodeF 7) := by
  have hp : Real.log ((21/160 : ℚ) : ℝ) ≤ ((-2030651377507/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((139/160 : ℚ) : ℝ) ≤ ((-1406998821/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/160 : ℚ)) (a := (-2030651377507/1000000000000 : ℚ))
      (b := (-1406998821/10000000000 : ℚ)) (t := (25448530196019/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_08 :
    Real.log 2 * nodeT 15 * nodeT 8 ≤
      Real.binEntropy (nodeX 15 * nodeX 8 + nodeF 15 * nodeF 8) := by
  have hp : Real.log ((3/20 : ℚ) : ℝ) ≤ ((-948559992441/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/20 : ℚ) : ℝ) ≤ ((-81259464747/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/20 : ℚ)) (a := (-948559992441/500000000000 : ℚ))
      (b := (-81259464747/500000000000 : ℚ)) (t := (27887541414663/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_09 :
    Real.log 2 * nodeT 15 * nodeT 9 ≤
      Real.binEntropy (nodeX 15 * nodeX 9 + nodeF 15 * nodeF 9) := by
  have hp : Real.log ((27/160 : ℚ) : ℝ) ≤ ((-889668474613/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((133/160 : ℚ) : ℝ) ≤ ((-184824687009/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/160 : ℚ)) (a := (-889668474613/500000000000 : ℚ))
      (b := (-184824687009/1000000000000 : ℚ)) (t := (59844224281989/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_10 :
    Real.log 2 * nodeT 15 * nodeT 10 ≤
      Real.binEntropy (nodeX 15 * nodeX 10 + nodeF 15 * nodeF 10) := by
  have hp : Real.log ((3/16 : ℚ) : ℝ) ≤ ((-52311763549/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/16 : ℚ) : ℝ) ≤ ((-8305574591/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/16 : ℚ)) (a := (-52311763549/31250000000 : ℚ))
      (b := (-8305574591/40000000000 : ℚ)) (t := (31787738197173/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_11 :
    Real.log 2 * nodeT 15 * nodeT 11 ≤
      Real.binEntropy (nodeX 15 * nodeX 11 + nodeF 15 * nodeF 11) := by
  have hp : Real.log ((33/160 : ℚ) : ℝ) ≤ ((-394666563441/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((127/160 : ℚ) : ℝ) ≤ ((-57746682193/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/160 : ℚ)) (a := (-394666563441/250000000000 : ℚ))
      (b := (-57746682193/250000000000 : ℚ)) (t := (66995411955087/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_12 :
    Real.log 2 * nodeT 15 * nodeT 12 ≤
      Real.binEntropy (nodeX 15 * nodeX 12 + nodeF 15 * nodeF 12) := by
  have hp : Real.log ((9/40 : ℚ) : ℝ) ≤ ((-745827438387/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/40 : ℚ) : ℝ) ≤ ((-2039137997/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/40 : ℚ)) (a := (-745827438387/500000000000 : ℚ))
      (b := (-2039137997/8000000000 : ℚ)) (t := (70125439274037/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_13 :
    Real.log 2 * nodeT 15 * nodeT 13 ≤
      Real.binEntropy (nodeX 15 * nodeX 13 + nodeF 15 * nodeF 13) := by
  have hp : Real.log ((39/160 : ℚ) : ℝ) ≤ ((-1411612169101/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((121/160 : ℚ) : ℝ) ≤ ((-139691634817/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/160 : ℚ)) (a := (-1411612169101/1000000000000 : ℚ))
      (b := (-139691634817/500000000000 : ℚ)) (t := (36491527891077/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_14 :
    Real.log 2 * nodeT 15 * nodeT 14 ≤
      Real.binEntropy (nodeX 15 * nodeX 14 + nodeF 15 * nodeF 14) := by
  have hp : Real.log ((21/80 : ℚ) : ℝ) ≤ ((-1337504196947/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((59/80 : ℚ) : ℝ) ≤ ((-60897838153/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/80 : ℚ)) (a := (-1337504196947/1000000000000 : ℚ))
      (b := (-60897838153/200000000000 : ℚ)) (t := (37791369838299/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_15_15 :
    Real.log 2 * nodeT 15 * nodeT 15 ≤
      Real.binEntropy (nodeX 15 * nodeX 15 + nodeF 15 * nodeF 15) := by
  have hp : Real.log ((9/32 : ℚ) : ℝ) ≤ ((-63425566273/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/32 : ℚ) : ℝ) ≤ ((-330241686867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/32 : ℚ)) (a := (-63425566273/50000000000 : ℚ))
      (b := (-330241686867/1000000000000 : ℚ)) (t := (77936567892561/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_15 (j : ℕ) (hj : j ≤ 15) :
    Real.log 2 * nodeT 15 * nodeT j ≤
      Real.binEntropy (nodeX 15 * nodeX j + nodeF 15 * nodeF j) := by
  interval_cases j
  · exact pair_15_00
  · exact pair_15_01
  · exact pair_15_02
  · exact pair_15_03
  · exact pair_15_04
  · exact pair_15_05
  · exact pair_15_06
  · exact pair_15_07
  · exact pair_15_08
  · exact pair_15_09
  · exact pair_15_10
  · exact pair_15_11
  · exact pair_15_12
  · exact pair_15_13
  · exact pair_15_14
  · exact pair_15_15

end Frankl.Certificate
