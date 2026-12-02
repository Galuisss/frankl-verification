import Frankl.CertificateNodes.Row22

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_24_00 :
    Real.log 2 * nodeT 24 * nodeT 0 ≤
      Real.binEntropy (nodeX 24 * nodeX 0 + nodeF 24 * nodeF 0) := by
  have h : 0 ≤ nodeX 24 * nodeX 0 + nodeF 24 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 24 * nodeX 0 + nodeF 24 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_24_01 :
    Real.log 2 * nodeT 24 * nodeT 1 ≤
      Real.binEntropy (nodeX 24 * nodeX 1 + nodeF 24 * nodeF 1) := by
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
      (b := (-25317807981/1000000000000 : ℚ)) (t := (292662488013/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_02 :
    Real.log 2 * nodeT 24 * nodeT 2 ≤
      Real.binEntropy (nodeX 24 * nodeX 2 + nodeF 24 * nodeF 2) := by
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
      (b := (-3205830899/62500000000 : ℚ)) (t := (165569260353/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_03 :
    Real.log 2 * nodeT 24 * nodeT 3 ≤
      Real.binEntropy (nodeX 24 * nodeX 3 + nodeF 24 * nodeF 3) := by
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
      (b := (-38980770733/500000000000 : ℚ)) (t := (2966294276463/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_04 :
    Real.log 2 * nodeT 24 * nodeT 4 ≤
      Real.binEntropy (nodeX 24 * nodeX 4 + nodeF 24 * nodeF 4) := by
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
      (b := (-52680257827/500000000000 : ℚ)) (t := (18700296635013/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_05 :
    Real.log 2 * nodeT 24 * nodeT 5 ≤
      Real.binEntropy (nodeX 24 * nodeX 5 + nodeF 24 * nodeF 5) := by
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
      (b := (-133531392621/1000000000000 : ℚ)) (t := (2783948312271/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_06 :
    Real.log 2 * nodeT 24 * nodeT 6 ≤
      Real.binEntropy (nodeX 24 * nodeX 6 + nodeF 24 * nodeF 6) := by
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
      (b := (-81259464747/500000000000 : ℚ)) (t := (12792689160951/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_07 :
    Real.log 2 * nodeT 24 * nodeT 7 ≤
      Real.binEntropy (nodeX 24 * nodeX 7 + nodeF 24 * nodeF 7) := by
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
      (b := (-48092973161/250000000000 : ℚ)) (t := (28667090751747/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_08 :
    Real.log 2 * nodeT 24 * nodeT 8 ≤
      Real.binEntropy (nodeX 24 * nodeX 8 + nodeF 24 * nodeF 8) := by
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
      (b := (-223143551311/1000000000000 : ℚ)) (t := (31414571860119/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_09 :
    Real.log 2 * nodeT 24 * nodeT 9 ≤
      Real.binEntropy (nodeX 24 * nodeX 9 + nodeF 24 * nodeF 9) := by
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
      (b := (-2039137997/8000000000 : ℚ)) (t := (67412923074357/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_10 :
    Real.log 2 * nodeT 24 * nodeT 10 ≤
      Real.binEntropy (nodeX 24 * nodeX 10 + nodeF 24 * nodeF 10) := by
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
      (b := (-2247516191/7812500000 : ℚ)) (t := (35808039547749/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_11 :
    Real.log 2 * nodeT 24 * nodeT 11 ≤
      Real.binEntropy (nodeX 24 * nodeX 11 + nodeF 24 * nodeF 11) := by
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
      (b := (-80395906031/250000000000 : ℚ)) (t := (75468545321631/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_12 :
    Real.log 2 * nodeT 24 * nodeT 12 ≤
      Real.binEntropy (nodeX 24 * nodeX 12 + nodeF 24 * nodeF 12) := by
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
      (b := (-71334988787/200000000000 : ℚ)) (t := (78994437642981/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_13 :
    Real.log 2 * nodeT 24 * nodeT 13 ≤
      Real.binEntropy (nodeX 24 * nodeX 13 + nodeF 24 * nodeF 13) := by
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
      (b := (-196521294053/500000000000 : ℚ)) (t := (41106733224501/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_14 :
    Real.log 2 * nodeT 24 * nodeT 14 ≤
      Real.binEntropy (nodeX 24 * nodeX 14 + nodeF 24 * nodeF 14) := by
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
      (b := (-430782916089/1000000000000 : ℚ)) (t := (42570970521387/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_15 :
    Real.log 2 * nodeT 24 * nodeT 15 ≤
      Real.binEntropy (nodeX 24 * nodeX 15 + nodeF 24 * nodeF 15) := by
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
      (b := (-235001814621/500000000000 : ℚ)) (t := (87793465769793/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_16 :
    Real.log 2 * nodeT 24 * nodeT 16 ≤
      Real.binEntropy (nodeX 24 * nodeX 16 + nodeF 24 * nodeF 16) := by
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
      (b := (-255412811881/500000000000 : ℚ)) (t := (18035891428443/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_17 :
    Real.log 2 * nodeT 24 * nodeT 17 ≤
      Real.binEntropy (nodeX 24 * nodeX 17 + nodeF 24 * nodeF 17) := by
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
      (b := (-553385238181/1000000000000 : ℚ)) (t := (92309551571433/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_18 :
    Real.log 2 * nodeT 24 * nodeT 18 ≤
      Real.binEntropy (nodeX 24 * nodeX 18 + nodeF 24 * nodeF 18) := by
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
      (b := (-37364812547/62500000000 : ℚ)) (t := (23547958524027/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_19 :
    Real.log 2 * nodeT 24 * nodeT 19 ≤
      Real.binEntropy (nodeX 24 * nodeX 19 + nodeF 24 * nodeF 19) := by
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
      (b := (-644357016387/1000000000000 : ℚ)) (t := (19166623366737/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_20 :
    Real.log 2 * nodeT 24 * nodeT 20 ≤
      Real.binEntropy (nodeX 24 * nodeX 20 + nodeF 24 * nodeF 20) := by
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
      (b := (-173286795139/250000000000 : ℚ)) (t := (19447819619109/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_21 :
    Real.log 2 * nodeT 24 * nodeT 21 ≤
      Real.binEntropy (nodeX 24 * nodeX 21 + nodeF 24 * nodeF 21) := by
  have hp : Real.log ((201/400 : ℚ) : ℝ) ≤ ((-137631927809/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((199/400 : ℚ) : ℝ) ≤ ((-34907986119/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (201/400 : ℚ)) (a := (-137631927809/200000000000 : ℚ))
      (b := (-34907986119/50000000000 : ℚ)) (t := (49117425330729/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_22 :
    Real.log 2 * nodeT 24 * nodeT 22 ≤
      Real.binEntropy (nodeX 24 * nodeX 22 + nodeF 24 * nodeF 22) := by
  have hp : Real.log ((503/1000 : ℚ) : ℝ) ≤ ((-687165108879/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((497/1000 : ℚ) : ℝ) ≤ ((-349582626441/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (503/1000 : ℚ)) (a := (-687165108879/1000000000000 : ℚ))
      (b := (-349582626441/500000000000 : ℚ)) (t := (49196087883999/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_23 :
    Real.log 2 * nodeT 24 * nodeT 23 ≤
      Real.binEntropy (nodeX 24 * nodeX 23 + nodeF 24 * nodeF 23) := by
  have hp : Real.log ((63/125 : ℚ) : ℝ) ≤ ((-685179010907/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((62/125 : ℚ) : ℝ) ≤ ((-350589676127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/125 : ℚ)) (a := (-685179010907/1000000000000 : ℚ))
      (b := (-350589676127/500000000000 : ℚ)) (t := (12333443053491/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_24_24 :
    Real.log 2 * nodeT 24 * nodeT 24 ≤
      Real.binEntropy (nodeX 24 * nodeX 24 + nodeF 24 * nodeF 24) := by
  have hp : Real.log ((101/200 : ℚ) : ℝ) ≤ ((-683196849703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((99/200 : ℚ) : ℝ) ≤ ((-70319751641/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (101/200 : ℚ)) (a := (-683196849703/1000000000000 : ℚ))
      (b := (-70319751641/100000000000 : ℚ)) (t := (98896998421809/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_24 (j : ℕ) (hj : j ≤ 24) :
    Real.log 2 * nodeT 24 * nodeT j ≤
      Real.binEntropy (nodeX 24 * nodeX j + nodeF 24 * nodeF j) := by
  interval_cases j
  · exact pair_24_00
  · exact pair_24_01
  · exact pair_24_02
  · exact pair_24_03
  · exact pair_24_04
  · exact pair_24_05
  · exact pair_24_06
  · exact pair_24_07
  · exact pair_24_08
  · exact pair_24_09
  · exact pair_24_10
  · exact pair_24_11
  · exact pair_24_12
  · exact pair_24_13
  · exact pair_24_14
  · exact pair_24_15
  · exact pair_24_16
  · exact pair_24_17
  · exact pair_24_18
  · exact pair_24_19
  · exact pair_24_20
  · exact pair_24_21
  · exact pair_24_22
  · exact pair_24_23
  · exact pair_24_24

end Frankl.Certificate
