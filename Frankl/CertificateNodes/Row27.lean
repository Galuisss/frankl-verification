import Frankl.CertificateNodes.Row25

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_27_00 :
    Real.log 2 * nodeT 27 * nodeT 0 ≤
      Real.binEntropy (nodeX 27 * nodeX 0 + nodeF 27 * nodeF 0) := by
  have h : 0 ≤ nodeX 27 * nodeX 0 + nodeF 27 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 27 * nodeX 0 + nodeF 27 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_27_01 :
    Real.log 2 * nodeT 27 * nodeT 1 ≤
      Real.binEntropy (nodeX 27 * nodeX 1 + nodeF 27 * nodeF 1) := by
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
      (b := (-25317807981/1000000000000 : ℚ)) (t := (293789707/2500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_02 :
    Real.log 2 * nodeT 27 * nodeT 2 ≤
      Real.binEntropy (nodeX 27 * nodeX 2 + nodeF 27 * nodeF 2) := by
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
      (b := (-3205830899/62500000000 : ℚ)) (t := (166206967/781250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_03 :
    Real.log 2 * nodeT 27 * nodeT 3 ≤
      Real.binEntropy (nodeX 27 * nodeX 3 + nodeF 27 * nodeF 3) := by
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
      (b := (-38980770733/500000000000 : ℚ)) (t := (2977719257/10000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_04 :
    Real.log 2 * nodeT 27 * nodeT 4 ≤
      Real.binEntropy (nodeX 27 * nodeX 4 + nodeF 27 * nodeF 4) := by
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
      (b := (-52680257827/500000000000 : ℚ)) (t := (18772322707/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_05 :
    Real.log 2 * nodeT 27 * nodeT 5 ≤
      Real.binEntropy (nodeX 27 * nodeX 5 + nodeF 27 * nodeF 5) := by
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
      (b := (-133531392621/1000000000000 : ℚ)) (t := (2794670969/6250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_06 :
    Real.log 2 * nodeT 27 * nodeT 6 ≤
      Real.binEntropy (nodeX 27 * nodeX 6 + nodeF 27 * nodeF 6) := by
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
      (b := (-81259464747/500000000000 : ℚ)) (t := (12841961489/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_07 :
    Real.log 2 * nodeT 27 * nodeT 7 ≤
      Real.binEntropy (nodeX 27 * nodeX 7 + nodeF 27 * nodeF 7) := by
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
      (b := (-48092973161/250000000000 : ℚ)) (t := (28777504933/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_08 :
    Real.log 2 * nodeT 27 * nodeT 8 ≤
      Real.binEntropy (nodeX 27 * nodeX 8 + nodeF 27 * nodeF 8) := by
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
      (b := (-223143551311/1000000000000 : ℚ)) (t := (31535568241/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_09 :
    Real.log 2 * nodeT 27 * nodeT 9 ≤
      Real.binEntropy (nodeX 27 * nodeX 9 + nodeF 27 * nodeF 9) := by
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
      (b := (-2039137997/8000000000 : ℚ)) (t := (67672570723/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_10 :
    Real.log 2 * nodeT 27 * nodeT 10 ≤
      Real.binEntropy (nodeX 27 * nodeX 10 + nodeF 27 * nodeF 10) := by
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
      (b := (-2247516191/7812500000 : ℚ)) (t := (35945957811/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_11 :
    Real.log 2 * nodeT 27 * nodeT 11 ≤
      Real.binEntropy (nodeX 27 * nodeX 11 + nodeF 27 * nodeF 11) := by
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
      (b := (-80395906031/250000000000 : ℚ)) (t := (75759220009/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_12 :
    Real.log 2 * nodeT 27 * nodeT 12 ≤
      Real.binEntropy (nodeX 27 * nodeX 12 + nodeF 27 * nodeF 12) := by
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
      (b := (-71334988787/200000000000 : ℚ)) (t := (79298692659/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_13 :
    Real.log 2 * nodeT 27 * nodeT 13 ≤
      Real.binEntropy (nodeX 27 * nodeX 13 + nodeF 27 * nodeF 13) := by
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
      (b := (-196521294053/500000000000 : ℚ)) (t := (41265059939/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_14 :
    Real.log 2 * nodeT 27 * nodeT 14 ≤
      Real.binEntropy (nodeX 27 * nodeX 14 + nodeF 27 * nodeF 14) := by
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
      (b := (-430782916089/1000000000000 : ℚ)) (t := (42734936893/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_15 :
    Real.log 2 * nodeT 27 * nodeT 15 ≤
      Real.binEntropy (nodeX 27 * nodeX 15 + nodeF 27 * nodeF 15) := by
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
      (b := (-235001814621/500000000000 : ℚ)) (t := (88131611127/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_16 :
    Real.log 2 * nodeT 27 * nodeT 16 ≤
      Real.binEntropy (nodeX 27 * nodeX 16 + nodeF 27 * nodeF 16) := by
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
      (b := (-255412811881/500000000000 : ℚ)) (t := (18105358477/20000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_17 :
    Real.log 2 * nodeT 27 * nodeT 17 ≤
      Real.binEntropy (nodeX 27 * nodeX 17 + nodeF 27 * nodeF 17) := by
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
      (b := (-553385238181/1000000000000 : ℚ)) (t := (92665091087/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_18 :
    Real.log 2 * nodeT 27 * nodeT 18 ≤
      Real.binEntropy (nodeX 27 * nodeX 18 + nodeF 27 * nodeF 18) := by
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
      (b := (-37364812547/62500000000 : ℚ)) (t := (23638655853/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_19 :
    Real.log 2 * nodeT 27 * nodeT 19 ≤
      Real.binEntropy (nodeX 27 * nodeX 19 + nodeF 27 * nodeF 19) := by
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
      (b := (-644357016387/1000000000000 : ℚ)) (t := (19240445543/20000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_20 :
    Real.log 2 * nodeT 27 * nodeT 20 ≤
      Real.binEntropy (nodeX 27 * nodeX 20 + nodeF 27 * nodeF 20) := by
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
      (b := (-173286795139/250000000000 : ℚ)) (t := (19522724851/20000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_21 :
    Real.log 2 * nodeT 27 * nodeT 21 ≤
      Real.binEntropy (nodeX 27 * nodeX 21 + nodeF 27 * nodeF 21) := by
  have hp : Real.log ((403/800 : ℚ) : ℝ) ≤ ((-342837582859/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((397/800 : ℚ) : ℝ) ≤ ((-700675446977/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (403/800 : ℚ)) (a := (-342837582859/500000000000 : ℚ))
      (b := (-700675446977/1000000000000 : ℚ)) (t := (49306606031/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_22 :
    Real.log 2 * nodeT 27 * nodeT 22 ≤
      Real.binEntropy (nodeX 27 * nodeX 22 + nodeF 27 * nodeF 22) := by
  have hp : Real.log ((1009/2000 : ℚ) : ℝ) ≤ ((-136837487837/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((991/2000 : ℚ) : ℝ) ≤ ((-702187925209/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1009/2000 : ℚ)) (a := (-136837487837/200000000000 : ℚ))
      (b := (-702187925209/1000000000000 : ℚ)) (t := (49385571561/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_23 :
    Real.log 2 * nodeT 27 * nodeT 23 ≤
      Real.binEntropy (nodeX 27 * nodeX 23 + nodeF 27 * nodeF 23) := by
  have hp : Real.log ((253/500 : ℚ) : ℝ) ≤ ((-681218609691/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((247/500 : ℚ) : ℝ) ≤ ((-705219761791/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (253/500 : ℚ)) (a := (-681218609691/1000000000000 : ℚ))
      (b := (-705219761791/1000000000000 : ℚ)) (t := (12380946549/12500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_24 :
    Real.log 2 * nodeT 27 * nodeT 24 ≤
      Real.binEntropy (nodeX 27 * nodeX 24 + nodeF 27 * nodeF 24) := by
  have hp : Real.log ((203/400 : ℚ) : ℝ) ≤ ((-678258568063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((197/400 : ℚ) : ℝ) ≤ ((-354130409183/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (203/400 : ℚ)) (a := (-678258568063/1000000000000 : ℚ))
      (b := (-354130409183/500000000000 : ℚ)) (t := (99277910151/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_25 :
    Real.log 2 * nodeT 27 * nodeT 25 ≤
      Real.binEntropy (nodeX 27 * nodeX 25 + nodeF 27 * nodeF 25) := by
  have hp : Real.log ((509/1000 : ℚ) : ℝ) ≤ ((-168826815607/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((491/1000 : ℚ) : ℝ) ≤ ((-44456946949/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (509/1000 : ℚ)) (a := (-168826815607/250000000000 : ℚ))
      (b := (-44456946949/62500000000 : ℚ)) (t := (49729386081/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_26 :
    Real.log 2 * nodeT 27 * nodeT 26 ≤
      Real.binEntropy (nodeX 27 * nodeX 26 + nodeF 27 * nodeF 26) := by
  have hp : Real.log ((1021/2000 : ℚ) : ℝ) ≤ ((-336182320687/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((979/2000 : ℚ) : ℝ) ≤ ((-44648176063/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1021/2000 : ℚ)) (a := (-336182320687/500000000000 : ℚ))
      (b := (-44648176063/62500000000 : ℚ)) (t := (49800764531/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_27_27 :
    Real.log 2 * nodeT 27 * nodeT 27 ≤
      Real.binEntropy (nodeX 27 * nodeX 27 + nodeF 27 * nodeF 27) := by
  have hp : Real.log ((409/800 : ℚ) : ℝ) ≤ ((-335448285811/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391/800 : ℚ) : ℝ) ≤ ((-715904167679/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (409/800 : ℚ)) (a := (-335448285811/500000000000 : ℚ))
      (b := (-715904167679/1000000000000 : ℚ)) (t := (99660289/100000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_27 (j : ℕ) (hj : j ≤ 27) :
    Real.log 2 * nodeT 27 * nodeT j ≤
      Real.binEntropy (nodeX 27 * nodeX j + nodeF 27 * nodeF j) := by
  interval_cases j
  · exact pair_27_00
  · exact pair_27_01
  · exact pair_27_02
  · exact pair_27_03
  · exact pair_27_04
  · exact pair_27_05
  · exact pair_27_06
  · exact pair_27_07
  · exact pair_27_08
  · exact pair_27_09
  · exact pair_27_10
  · exact pair_27_11
  · exact pair_27_12
  · exact pair_27_13
  · exact pair_27_14
  · exact pair_27_15
  · exact pair_27_16
  · exact pair_27_17
  · exact pair_27_18
  · exact pair_27_19
  · exact pair_27_20
  · exact pair_27_21
  · exact pair_27_22
  · exact pair_27_23
  · exact pair_27_24
  · exact pair_27_25
  · exact pair_27_26
  · exact pair_27_27

end Frankl.Certificate
