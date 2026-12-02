import Frankl.CertificateNodes.Row24

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_26_00 :
    Real.log 2 * nodeT 26 * nodeT 0 ≤
      Real.binEntropy (nodeX 26 * nodeX 0 + nodeF 26 * nodeF 0) := by
  have h : 0 ≤ nodeX 26 * nodeX 0 + nodeF 26 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 26 * nodeX 0 + nodeF 26 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_26_01 :
    Real.log 2 * nodeT 26 * nodeT 1 ≤
      Real.binEntropy (nodeX 26 * nodeX 1 + nodeF 26 * nodeF 1) := by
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
      (b := (-25317807981/1000000000000 : ℚ)) (t := (146808243953/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_02 :
    Real.log 2 * nodeT 26 * nodeT 2 ≤
      Real.binEntropy (nodeX 26 * nodeX 2 + nodeF 26 * nodeF 2) := by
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
      (b := (-3205830899/62500000000 : ℚ)) (t := (83054485493/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_03 :
    Real.log 2 * nodeT 26 * nodeT 3 ≤
      Real.binEntropy (nodeX 26 * nodeX 3 + nodeF 26 * nodeF 3) := by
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
      (b := (-38980770733/500000000000 : ℚ)) (t := (1487981793403/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_04 :
    Real.log 2 * nodeT 26 * nodeT 4 ≤
      Real.binEntropy (nodeX 26 * nodeX 4 + nodeF 26 * nodeF 4) := by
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
      (b := (-52680257827/500000000000 : ℚ)) (t := (9380627250953/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_05 :
    Real.log 2 * nodeT 26 * nodeT 5 ≤
      Real.binEntropy (nodeX 26 * nodeX 5 + nodeF 26 * nodeF 5) := by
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
      (b := (-133531392621/1000000000000 : ℚ)) (t := (1396511612251/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_06 :
    Real.log 2 * nodeT 26 * nodeT 6 ≤
      Real.binEntropy (nodeX 26 * nodeX 6 + nodeF 26 * nodeF 6) := by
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
      (b := (-81259464747/500000000000 : ℚ)) (t := (6417194919331/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_07 :
    Real.log 2 * nodeT 26 * nodeT 7 ≤
      Real.binEntropy (nodeX 26 * nodeX 7 + nodeF 26 * nodeF 7) := by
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
      (b := (-48092973161/250000000000 : ℚ)) (t := (14380268824607/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_08 :
    Real.log 2 * nodeT 26 * nodeT 8 ≤
      Real.binEntropy (nodeX 26 * nodeX 8 + nodeF 26 * nodeF 8) := by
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
      (b := (-223143551311/1000000000000 : ℚ)) (t := (15758487398339/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_09 :
    Real.log 2 * nodeT 26 * nodeT 9 ≤
      Real.binEntropy (nodeX 26 * nodeX 9 + nodeF 26 * nodeF 9) := by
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
      (b := (-2039137997/8000000000 : ℚ)) (t := (33816335409017/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_10 :
    Real.log 2 * nodeT 26 * nodeT 10 ≤
      Real.binEntropy (nodeX 26 * nodeX 10 + nodeF 26 * nodeF 10) := by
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
      (b := (-2247516191/7812500000 : ℚ)) (t := (17962381995369/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_11 :
    Real.log 2 * nodeT 26 * nodeT 11 ≤
      Real.binEntropy (nodeX 26 * nodeX 11 + nodeF 26 * nodeF 11) := by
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
      (b := (-80395906031/250000000000 : ℚ)) (t := (37857276098411/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_12 :
    Real.log 2 * nodeT 26 * nodeT 12 ≤
      Real.binEntropy (nodeX 26 * nodeX 12 + nodeF 26 * nodeF 12) := by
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
      (b := (-71334988787/200000000000 : ℚ)) (t := (39625968982761/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_13 :
    Real.log 2 * nodeT 26 * nodeT 13 ≤
      Real.binEntropy (nodeX 26 * nodeX 13 + nodeF 26 * nodeF 13) := by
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
      (b := (-196521294053/500000000000 : ℚ)) (t := (20620364981881/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_14 :
    Real.log 2 * nodeT 26 * nodeT 14 ≤
      Real.binEntropy (nodeX 26 * nodeX 14 + nodeF 26 * nodeF 14) := by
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
      (b := (-430782916089/1000000000000 : ℚ)) (t := (21354870137447/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_15 :
    Real.log 2 * nodeT 26 * nodeT 15 ≤
      Real.binEntropy (nodeX 26 * nodeX 15 + nodeF 26 * nodeF 15) := by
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
      (b := (-235001814621/500000000000 : ℚ)) (t := (44039824262133/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_16 :
    Real.log 2 * nodeT 26 * nodeT 16 ≤
      Real.binEntropy (nodeX 26 * nodeX 16 + nodeF 26 * nodeF 16) := by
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
      (b := (-255412811881/500000000000 : ℚ)) (t := (9047341757783/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_17 :
    Real.log 2 * nodeT 26 * nodeT 17 ≤
      Real.binEntropy (nodeX 26 * nodeX 17 + nodeF 26 * nodeF 17) := by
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
      (b := (-553385238181/1000000000000 : ℚ)) (t := (46305227766973/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_18 :
    Real.log 2 * nodeT 26 * nodeT 18 ≤
      Real.binEntropy (nodeX 26 * nodeX 18 + nodeF 26 * nodeF 18) := by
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
      (b := (-37364812547/62500000000 : ℚ)) (t := (11812359223287/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_19 :
    Real.log 2 * nodeT 26 * nodeT 19 ≤
      Real.binEntropy (nodeX 26 * nodeX 19 + nodeF 26 * nodeF 19) := by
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
      (b := (-644357016387/1000000000000 : ℚ)) (t := (9614550665797/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_20 :
    Real.log 2 * nodeT 26 * nodeT 20 ≤
      Real.binEntropy (nodeX 26 * nodeX 20 + nodeF 26 * nodeF 20) := by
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
      (b := (-173286795139/250000000000 : ℚ)) (t := (9755607103529/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_21 :
    Real.log 2 * nodeT 26 * nodeT 21 ≤
      Real.binEntropy (nodeX 26 * nodeX 21 + nodeF 26 * nodeF 21) := by
  have hp : Real.log ((1007/2000 : ℚ) : ℝ) ≤ ((-34308578341/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((993/2000 : ℚ) : ℝ) ≤ ((-700171795493/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1007/2000 : ℚ)) (a := (-34308578341/50000000000 : ℚ))
      (b := (-700171795493/1000000000000 : ℚ)) (t := (24638767370749/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_22 :
    Real.log 2 * nodeT 26 * nodeT 22 ≤
      Real.binEntropy (nodeX 26 * nodeX 22 + nodeF 26 * nodeF 22) := by
  have hp : Real.log ((2521/5000 : ℚ) : ℝ) ≤ ((-27391290569/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2479/5000 : ℚ) : ℝ) ≤ ((-350791329689/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2521/5000 : ℚ)) (a := (-27391290569/40000000000 : ℚ))
      (b := (-350791329689/500000000000 : ℚ)) (t := (24678226856619/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_23 :
    Real.log 2 * nodeT 26 * nodeT 23 ≤
      Real.binEntropy (nodeX 26 * nodeX 23 + nodeF 26 * nodeF 23) := by
  have hp : Real.log ((316/625 : ℚ) : ℝ) ≤ ((-341004718073/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((309/625 : ℚ) : ℝ) ≤ ((-140882074567/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (316/625 : ℚ)) (a := (-341004718073/500000000000 : ℚ))
      (b := (-140882074567/200000000000 : ℚ)) (t := (6186823357071/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_24 :
    Real.log 2 * nodeT 26 * nodeT 24 ≤
      Real.binEntropy (nodeX 26 * nodeX 24 + nodeF 26 * nodeF 24) := by
  have hp : Real.log ((507/1000 : ℚ) : ℝ) ≤ ((-679244275387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((493/1000 : ℚ) : ℝ) ≤ ((-88405763117/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (507/1000 : ℚ)) (a := (-679244275387/1000000000000 : ℚ))
      (b := (-88405763117/125000000000 : ℚ)) (t := (49609687832229/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_25 :
    Real.log 2 * nodeT 26 * nodeT 25 ≤
      Real.binEntropy (nodeX 26 * nodeX 25 + nodeF 26 * nodeF 25) := by
  have hp : Real.log ((1271/2500 : ℚ) : ℝ) ≤ ((-676486739663/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1229/2500 : ℚ) : ℝ) ≤ ((-710089901287/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1271/2500 : ℚ)) (a := (-676486739663/1000000000000 : ℚ))
      (b := (-710089901287/1000000000000 : ℚ)) (t := (24850032759699/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_26_26 :
    Real.log 2 * nodeT 26 * nodeT 26 ≤
      Real.binEntropy (nodeX 26 * nodeX 26 + nodeF 26 * nodeF 26) := by
  have hp : Real.log ((2549/5000 : ℚ) : ℝ) ≤ ((-673736787037/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2451/5000 : ℚ) : ℝ) ≤ ((-142588361577/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2549/5000 : ℚ)) (a := (-673736787037/1000000000000 : ℚ))
      (b := (-142588361577/200000000000 : ℚ)) (t := (24885700942249/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_26 (j : ℕ) (hj : j ≤ 26) :
    Real.log 2 * nodeT 26 * nodeT j ≤
      Real.binEntropy (nodeX 26 * nodeX j + nodeF 26 * nodeF j) := by
  interval_cases j
  · exact pair_26_00
  · exact pair_26_01
  · exact pair_26_02
  · exact pair_26_03
  · exact pair_26_04
  · exact pair_26_05
  · exact pair_26_06
  · exact pair_26_07
  · exact pair_26_08
  · exact pair_26_09
  · exact pair_26_10
  · exact pair_26_11
  · exact pair_26_12
  · exact pair_26_13
  · exact pair_26_14
  · exact pair_26_15
  · exact pair_26_16
  · exact pair_26_17
  · exact pair_26_18
  · exact pair_26_19
  · exact pair_26_20
  · exact pair_26_21
  · exact pair_26_22
  · exact pair_26_23
  · exact pair_26_24
  · exact pair_26_25
  · exact pair_26_26

end Frankl.Certificate
