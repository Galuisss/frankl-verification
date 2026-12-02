import Frankl.CertificateNodes.Row21

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_23_00 :
    Real.log 2 * nodeT 23 * nodeT 0 ≤
      Real.binEntropy (nodeX 23 * nodeX 0 + nodeF 23 * nodeF 0) := by
  have h : 0 ≤ nodeX 23 * nodeX 0 + nodeF 23 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 23 * nodeX 0 + nodeF 23 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_23_01 :
    Real.log 2 * nodeT 23 * nodeT 1 ≤
      Real.binEntropy (nodeX 23 * nodeX 1 + nodeF 23 * nodeF 1) := by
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
      (b := (-25317807981/1000000000000 : ℚ)) (t := (36497934087/312500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_02 :
    Real.log 2 * nodeT 23 * nodeT 2 ≤
      Real.binEntropy (nodeX 23 * nodeX 2 + nodeF 23 * nodeF 2) := by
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
      (b := (-3205830899/62500000000 : ℚ)) (t := (20648139747/97656250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_03 :
    Real.log 2 * nodeT 23 * nodeT 3 ≤
      Real.binEntropy (nodeX 23 * nodeX 3 + nodeF 23 * nodeF 3) := by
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
      (b := (-38980770733/500000000000 : ℚ)) (t := (369926510637/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_04 :
    Real.log 2 * nodeT 23 * nodeT 4 ≤
      Real.binEntropy (nodeX 23 * nodeX 4 + nodeF 23 * nodeF 4) := by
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
      (b := (-52680257827/500000000000 : ℚ)) (t := (2332113687087/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_05 :
    Real.log 2 * nodeT 23 * nodeT 5 ≤
      Real.binEntropy (nodeX 23 * nodeX 5 + nodeF 23 * nodeF 5) := by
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
      (b := (-133531392621/1000000000000 : ℚ)) (t := (347186148429/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_06 :
    Real.log 2 * nodeT 23 * nodeT 6 ≤
      Real.binEntropy (nodeX 23 * nodeX 6 + nodeF 23 * nodeF 6) := by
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
      (b := (-81259464747/500000000000 : ℚ)) (t := (1595376055749/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_07 :
    Real.log 2 * nodeT 23 * nodeT 7 ≤
      Real.binEntropy (nodeX 23 * nodeX 7 + nodeF 23 * nodeF 7) := by
  have hp : Real.log ((7/40 : ℚ) : ℝ) ≤ ((-348593861011/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33/40 : ℚ) : ℝ) ≤ ((-48092973161/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/40 : ℚ)) (a := (-348593861011/200000000000 : ℚ))
      (b := (-48092973161/250000000000 : ℚ)) (t := (3575072418153/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_08 :
    Real.log 2 * nodeT 23 * nodeT 8 ≤
      Real.binEntropy (nodeX 23 * nodeX 8 + nodeF 23 * nodeF 8) := by
  have hp : Real.log ((1/5 : ℚ) : ℝ) ≤ ((-1609437912431/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4/5 : ℚ) : ℝ) ≤ ((-223143551311/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/5 : ℚ)) (a := (-1609437912431/1000000000000 : ℚ))
      (b := (-223143551311/1000000000000 : ℚ)) (t := (3917710742181/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_09 :
    Real.log 2 * nodeT 23 * nodeT 9 ≤
      Real.binEntropy (nodeX 23 * nodeX 9 + nodeF 23 * nodeF 9) := by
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
      (b := (-2039137997/8000000000 : ℚ)) (t := (8407064532543/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_10 :
    Real.log 2 * nodeT 23 * nodeT 10 ≤
      Real.binEntropy (nodeX 23 * nodeX 10 + nodeF 23 * nodeF 10) := by
  have hp : Real.log ((1/4 : ℚ) : ℝ) ≤ ((-346573590279/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3/4 : ℚ) : ℝ) ≤ ((-2247516191/7812500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/4 : ℚ)) (a := (-346573590279/250000000000 : ℚ))
      (b := (-2247516191/7812500000 : ℚ)) (t := (4465620025551/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_11 :
    Real.log 2 * nodeT 23 * nodeT 11 ≤
      Real.binEntropy (nodeX 23 * nodeX 11 + nodeF 23 * nodeF 11) := by
  have hp : Real.log ((11/40 : ℚ) : ℝ) ≤ ((-20171627833/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/40 : ℚ) : ℝ) ≤ ((-80395906031/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/40 : ℚ)) (a := (-20171627833/15625000000 : ℚ))
      (b := (-80395906031/250000000000 : ℚ)) (t := (9411681051069/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_12 :
    Real.log 2 * nodeT 23 * nodeT 12 ≤
      Real.binEntropy (nodeX 23 * nodeX 12 + nodeF 23 * nodeF 12) := by
  have hp : Real.log ((3/10 : ℚ) : ℝ) ≤ ((-601986402161/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/10 : ℚ) : ℝ) ≤ ((-71334988787/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/10 : ℚ)) (a := (-601986402161/500000000000 : ℚ))
      (b := (-71334988787/200000000000 : ℚ)) (t := (9851395024719/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_13 :
    Real.log 2 * nodeT 23 * nodeT 13 ≤
      Real.binEntropy (nodeX 23 * nodeX 13 + nodeF 23 * nodeF 13) := by
  have hp : Real.log ((13/40 : ℚ) : ℝ) ≤ ((-1123930096649/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27/40 : ℚ) : ℝ) ≤ ((-196521294053/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/40 : ℚ)) (a := (-1123930096649/1000000000000 : ℚ))
      (b := (-196521294053/500000000000 : ℚ)) (t := (5126420027199/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_14 :
    Real.log 2 * nodeT 23 * nodeT 14 ≤
      Real.binEntropy (nodeX 23 * nodeX 14 + nodeF 23 * nodeF 14) := by
  have hp : Real.log ((7/20 : ℚ) : ℝ) ≤ ((-209964424899/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/20 : ℚ) : ℝ) ≤ ((-430782916089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/20 : ℚ)) (a := (-209964424899/200000000000 : ℚ))
      (b := (-430782916089/1000000000000 : ℚ)) (t := (5309025036513/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_15 :
    Real.log 2 * nodeT 23 * nodeT 15 ≤
      Real.binEntropy (nodeX 23 * nodeX 15 + nodeF 23 * nodeF 15) := by
  have hp : Real.log ((3/8 : ℚ) : ℝ) ≤ ((-61301828313/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5/8 : ℚ) : ℝ) ≤ ((-235001814621/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/8 : ℚ)) (a := (-61301828313/62500000000 : ℚ))
      (b := (-235001814621/500000000000 : ℚ)) (t := (10948721678307/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_16 :
    Real.log 2 * nodeT 23 * nodeT 16 ≤
      Real.binEntropy (nodeX 23 * nodeX 16 + nodeF 23 * nodeF 16) := by
  have hp : Real.log ((2/5 : ℚ) : ℝ) ≤ ((-916290731871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3/5 : ℚ) : ℝ) ≤ ((-255412811881/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2/5 : ℚ)) (a := (-916290731871/1000000000000 : ℚ))
      (b := (-255412811881/500000000000 : ℚ)) (t := (2249255724657/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_17 :
    Real.log 2 * nodeT 23 * nodeT 17 ≤
      Real.binEntropy (nodeX 23 * nodeX 17 + nodeF 23 * nodeF 17) := by
  have hp : Real.log ((17/40 : ℚ) : ℝ) ≤ ((-427833055027/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/40 : ℚ) : ℝ) ≤ ((-553385238181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/40 : ℚ)) (a := (-427833055027/500000000000 : ℚ))
      (b := (-553385238181/1000000000000 : ℚ)) (t := (11511922664667/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_18 :
    Real.log 2 * nodeT 23 * nodeT 18 ≤
      Real.binEntropy (nodeX 23 * nodeX 18 + nodeF 23 * nodeF 18) := by
  have hp : Real.log ((9/20 : ℚ) : ℝ) ≤ ((-399253848107/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11/20 : ℚ) : ℝ) ≤ ((-37364812547/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/20 : ℚ)) (a := (-399253848107/500000000000 : ℚ))
      (b := (-37364812547/62500000000 : ℚ)) (t := (2936665521873/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_19 :
    Real.log 2 * nodeT 23 * nodeT 19 ≤
      Real.binEntropy (nodeX 23 * nodeX 19 + nodeF 23 * nodeF 19) := by
  have hp : Real.log ((19/40 : ℚ) : ℝ) ≤ ((-11631882421/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21/40 : ℚ) : ℝ) ≤ ((-644357016387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/40 : ℚ)) (a := (-11631882421/15625000000 : ℚ))
      (b := (-644357016387/1000000000000 : ℚ)) (t := (2390269286163/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_20 :
    Real.log 2 * nodeT 23 * nodeT 20 ≤
      Real.binEntropy (nodeX 23 * nodeX 20 + nodeF 23 * nodeF 20) := by
  have hp : Real.log ((1/2 : ℚ) : ℝ) ≤ ((-173286795139/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1/2 : ℚ) : ℝ) ≤ ((-173286795139/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/2 : ℚ)) (a := (-173286795139/250000000000 : ℚ))
      (b := (-173286795139/250000000000 : ℚ)) (t := (2425337266191/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_21 :
    Real.log 2 * nodeT 23 * nodeT 21 ≤
      Real.binEntropy (nodeX 23 * nodeX 21 + nodeF 23 * nodeF 21) := by
  have hp : Real.log ((251/500 : ℚ) : ℝ) ≤ ((-689155159287/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((249/500 : ℚ) : ℝ) ≤ ((-348577600977/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (251/500 : ℚ)) (a := (-689155159287/1000000000000 : ℚ))
      (b := (-348577600977/500000000000 : ℚ)) (t := (6125433308571/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_22 :
    Real.log 2 * nodeT 23 * nodeT 22 ≤
      Real.binEntropy (nodeX 23 * nodeX 22 + nodeF 23 * nodeF 22) := by
  have hp : Real.log ((314/625 : ℚ) : ℝ) ≤ ((-27534346553/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((311/625 : ℚ) : ℝ) ≤ ((-348979368777/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (314/625 : ℚ)) (a := (-27534346553/40000000000 : ℚ))
      (b := (-348979368777/500000000000 : ℚ)) (t := (6135243314301/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_23_23 :
    Real.log 2 * nodeT 23 * nodeT 23 ≤
      Real.binEntropy (nodeX 23 * nodeX 23 + nodeF 23 * nodeF 23) := by
  have hp : Real.log ((629/1250 : ℚ) : ℝ) ≤ ((-85845946699/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((621/1250 : ℚ) : ℝ) ≤ ((-699567748359/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (629/1250 : ℚ)) (a := (-85845946699/125000000000 : ℚ))
      (b := (-699567748359/1000000000000 : ℚ)) (t := (1538103481209/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_23 (j : ℕ) (hj : j ≤ 23) :
    Real.log 2 * nodeT 23 * nodeT j ≤
      Real.binEntropy (nodeX 23 * nodeX j + nodeF 23 * nodeF j) := by
  interval_cases j
  · exact pair_23_00
  · exact pair_23_01
  · exact pair_23_02
  · exact pair_23_03
  · exact pair_23_04
  · exact pair_23_05
  · exact pair_23_06
  · exact pair_23_07
  · exact pair_23_08
  · exact pair_23_09
  · exact pair_23_10
  · exact pair_23_11
  · exact pair_23_12
  · exact pair_23_13
  · exact pair_23_14
  · exact pair_23_15
  · exact pair_23_16
  · exact pair_23_17
  · exact pair_23_18
  · exact pair_23_19
  · exact pair_23_20
  · exact pair_23_21
  · exact pair_23_22
  · exact pair_23_23

end Frankl.Certificate
