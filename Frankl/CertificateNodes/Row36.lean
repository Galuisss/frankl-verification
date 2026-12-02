import Frankl.CertificateNodes.Row34

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_36_00 :
    Real.log 2 * nodeT 36 * nodeT 0 ≤
      Real.binEntropy (nodeX 36 * nodeX 0 + nodeF 36 * nodeF 0) := by
  have h : 0 ≤ nodeX 36 * nodeX 0 + nodeF 36 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 36 * nodeX 0 + nodeF 36 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_36_01 :
    Real.log 2 * nodeT 36 * nodeT 1 ≤
      Real.binEntropy (nodeX 36 * nodeX 1 + nodeF 36 * nodeF 1) := by
  have hp : Real.log ((4643277/200000000 : ℚ) : ℝ) ≤ ((-117590531237/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195356723/200000000 : ℚ) : ℝ) ≤ ((-23490130483/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/200000000 : ℚ)) (a := (-117590531237/31250000000 : ℚ))
      (b := (-23490130483/1000000000000 : ℚ)) (t := (294289970571/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_02 :
    Real.log 2 * nodeT 36 * nodeT 2 ≤
      Real.binEntropy (nodeX 36 * nodeX 2 + nodeF 36 * nodeF 2) := by
  have hp : Real.log ((4643277/100000000 : ℚ) : ℝ) ≤ ((-191859363689/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95356723/100000000 : ℚ) : ℝ) ≤ ((-47545347771/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/100000000 : ℚ)) (a := (-191859363689/62500000000 : ℚ))
      (b := (-47545347771/1000000000000 : ℚ)) (t := (166489983351/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_03 :
    Real.log 2 * nodeT 36 * nodeT 3 ≤
      Real.binEntropy (nodeX 36 * nodeX 3 + nodeF 36 * nodeF 3) := by
  have hp : Real.log ((13929831/200000000 : ℚ) : ℝ) ≤ ((-532856942183/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((186070169/200000000 : ℚ) : ℝ) ≤ ((-14438702257/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13929831/200000000 : ℚ)) (a := (-532856942183/200000000000 : ℚ))
      (b := (-14438702257/200000000000 : ℚ)) (t := (2982789701721/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_04 :
    Real.log 2 * nodeT 36 * nodeT 4 ≤
      Real.binEntropy (nodeX 36 * nodeX 4 + nodeF 36 * nodeF 4) := by
  have hp : Real.log ((4643277/50000000 : ℚ) : ℝ) ≤ ((-18567208113/7812500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45356723/50000000 : ℚ) : ℝ) ≤ ((-97464592883/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/50000000 : ℚ)) (a := (-18567208113/7812500000 : ℚ))
      (b := (-97464592883/1000000000000 : ℚ)) (t := (18804288119571/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_05 :
    Real.log 2 * nodeT 36 * nodeT 5 ≤
      Real.binEntropy (nodeX 36 * nodeX 5 + nodeF 36 * nodeF 5) := by
  have hp : Real.log ((4643277/40000000 : ℚ) : ℝ) ≤ ((-2153459087149/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35356723/40000000 : ℚ) : ℝ) ≤ ((-4935635839/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/40000000 : ℚ)) (a := (-2153459087149/1000000000000 : ℚ))
      (b := (-4935635839/40000000000 : ℚ)) (t := (2799429720057/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_06 :
    Real.log 2 * nodeT 36 * nodeT 6 ≤
      Real.binEntropy (nodeX 36 * nodeX 6 + nodeF 36 * nodeF 6) := by
  have hp : Real.log ((13929831/100000000 : ℚ) : ℝ) ≤ ((-394227506071/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((86070169/100000000 : ℚ) : ℝ) ≤ ((-150007303807/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13929831/100000000 : ℚ)) (a := (-394227506071/200000000000 : ℚ))
      (b := (-150007303807/1000000000000 : ℚ)) (t := (12863828713617/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_07 :
    Real.log 2 * nodeT 36 * nodeT 7 ≤
      Real.binEntropy (nodeX 36 * nodeX 7 + nodeF 36 * nodeF 7) := by
  have hp : Real.log ((32502939/200000000 : ℚ) : ℝ) ≤ ((-56780839079/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167497061/200000000 : ℚ) : ℝ) ≤ ((-88675780851/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (32502939/200000000 : ℚ)) (a := (-56780839079/31250000000 : ℚ))
      (b := (-88675780851/500000000000 : ℚ)) (t := (28826507117349/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_08 :
    Real.log 2 * nodeT 36 * nodeT 8 ≤
      Real.binEntropy (nodeX 36 * nodeX 8 + nodeF 36 * nodeF 8) := by
  have hp : Real.log ((4643277/25000000 : ℚ) : ℝ) ≤ ((-105215966119/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20356723/25000000 : ℚ) : ℝ) ≤ ((-41092919797/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/25000000 : ℚ)) (a := (-105215966119/62500000000 : ℚ))
      (b := (-41092919797/200000000000 : ℚ)) (t := (31589266841073/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_09 :
    Real.log 2 * nodeT 36 * nodeT 9 ≤
      Real.binEntropy (nodeX 36 * nodeX 9 + nodeF 36 * nodeF 9) := by
  have hp : Real.log ((41789493/200000000 : ℚ) : ℝ) ≤ ((-1565672422247/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((158210507/200000000 : ℚ) : ℝ) ≤ ((-234390897487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (41789493/200000000 : ℚ)) (a := (-1565672422247/1000000000000 : ℚ))
      (b := (-234390897487/1000000000000 : ℚ)) (t := (67787803221219/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_10 :
    Real.log 2 * nodeT 36 * nodeT 10 ≤
      Real.binEntropy (nodeX 36 * nodeX 10 + nodeF 36 * nodeF 10) := by
  have hp : Real.log ((4643277/20000000 : ℚ) : ℝ) ≤ ((-1460311906589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15356723/20000000 : ℚ) : ℝ) ≤ ((-264178914947/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/20000000 : ℚ)) (a := (-1460311906589/1000000000000 : ℚ))
      (b := (-264178914947/1000000000000 : ℚ)) (t := (36007166399283/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_11 :
    Real.log 2 * nodeT 36 * nodeT 11 ≤
      Real.binEntropy (nodeX 36 * nodeX 11 + nodeF 36 * nodeF 11) := by
  have hp : Real.log ((51076047/200000000 : ℚ) : ℝ) ≤ ((-273000345357/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((148923953/200000000 : ℚ) : ℝ) ≤ ((-294881573439/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51076047/200000000 : ℚ)) (a := (-273000345357/200000000000 : ℚ))
      (b := (-294881573439/1000000000000 : ℚ)) (t := (75888222411177/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_12 :
    Real.log 2 * nodeT 36 * nodeT 12 ≤
      Real.binEntropy (nodeX 36 * nodeX 12 + nodeF 36 * nodeF 12) := by
  have hp : Real.log ((13929831/50000000 : ℚ) : ℝ) ≤ ((-319497587449/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((36070169/50000000 : ℚ) : ℝ) ≤ ((-163278412593/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13929831/50000000 : ℚ)) (a := (-319497587449/250000000000 : ℚ))
      (b := (-163278412593/500000000000 : ℚ)) (t := (79433722056627/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_13 :
    Real.log 2 * nodeT 36 * nodeT 13 ≤
      Real.binEntropy (nodeX 36 * nodeX 13 + nodeF 36 * nodeF 13) := by
  have hp : Real.log ((60362601/200000000 : ℚ) : ℝ) ≤ ((-598973821061/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((139637399/200000000 : ℚ) : ℝ) ≤ ((-359268310949/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (60362601/200000000 : ℚ)) (a := (-598973821061/500000000000 : ℚ))
      (b := (-359268310949/1000000000000 : ℚ)) (t := (41335325866467/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_14 :
    Real.log 2 * nodeT 36 * nodeT 14 ≤
      Real.binEntropy (nodeX 36 * nodeX 14 + nodeF 36 * nodeF 14) := by
  have hp : Real.log ((32502939/100000000 : ℚ) : ℝ) ≤ ((-70239979373/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67497061/100000000 : ℚ) : ℝ) ≤ ((-78617225959/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (32502939/100000000 : ℚ)) (a := (-70239979373/62500000000 : ℚ))
      (b := (-78617225959/200000000000 : ℚ)) (t := (42807705719229/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_15 :
    Real.log 2 * nodeT 36 * nodeT 15 ≤
      Real.binEntropy (nodeX 36 * nodeX 15 + nodeF 36 * nodeF 15) := by
  have hp : Real.log ((13929831/40000000 : ℚ) : ℝ) ≤ ((-1054846798481/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26070169/40000000 : ℚ) : ℝ) ≤ ((-428087743639/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13929831/40000000 : ℚ)) (a := (-1054846798481/1000000000000 : ℚ))
      (b := (-428087743639/1000000000000 : ℚ)) (t := (88281681171831/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_16 :
    Real.log 2 * nodeT 36 * nodeT 16 ≤
      Real.binEntropy (nodeX 36 * nodeX 16 + nodeF 36 * nodeF 16) := by
  have hp : Real.log ((4643277/12500000 : ℚ) : ℝ) ≤ ((-30947133667/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7856723/12500000 : ℚ) : ℝ) ≤ ((-464359045919/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/12500000 : ℚ)) (a := (-30947133667/31250000000 : ℚ))
      (b := (-464359045919/1000000000000 : ℚ)) (t := (18136188186381/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_17 :
    Real.log 2 * nodeT 36 * nodeT 17 ≤
      Real.binEntropy (nodeX 36 * nodeX 17 + nodeF 36 * nodeF 17) := by
  have hp : Real.log ((78935709/200000000 : ℚ) : ℝ) ≤ ((-929683655527/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((121064291/200000000 : ℚ) : ℝ) ≤ ((-20079825259/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (78935709/200000000 : ℚ)) (a := (-929683655527/1000000000000 : ℚ))
      (b := (-20079825259/40000000000 : ℚ)) (t := (92822880717711/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_18 :
    Real.log 2 * nodeT 36 * nodeT 18 ≤
      Real.binEntropy (nodeX 36 * nodeX 18 + nodeF 36 * nodeF 18) := by
  have hp : Real.log ((41789493/100000000 : ℚ) : ℝ) ≤ ((-872525241687/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((58210507/100000000 : ℚ) : ℝ) ≤ ((-108220862979/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (41789493/100000000 : ℚ)) (a := (-872525241687/1000000000000 : ℚ))
      (b := (-108220862979/200000000000 : ℚ)) (t := (23678907632109/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_19 :
    Real.log 2 * nodeT 36 * nodeT 19 ≤
      Real.binEntropy (nodeX 36 * nodeX 19 + nodeF 36 * nodeF 19) := by
  have hp : Real.log ((88222263/200000000 : ℚ) : ℝ) ≤ ((-818458020417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((111777737/200000000 : ℚ) : ℝ) ≤ ((-36362809877/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (88222263/200000000 : ℚ)) (a := (-818458020417/1000000000000 : ℚ))
      (b := (-36362809877/62500000000 : ℚ)) (t := (19273208072679/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_20 :
    Real.log 2 * nodeT 36 * nodeT 20 ≤
      Real.binEntropy (nodeX 36 * nodeX 20 + nodeF 36 * nodeF 20) := by
  have hp : Real.log ((4643277/10000000 : ℚ) : ℝ) ≤ ((-76716472603/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5356723/10000000 : ℚ) : ℝ) ≤ ((-312116342737/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4643277/10000000 : ℚ)) (a := (-76716472603/100000000000 : ℚ))
      (b := (-312116342737/500000000000 : ℚ)) (t := (19555968044403/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_21 :
    Real.log 2 * nodeT 36 * nodeT 21 ≤
      Real.binEntropy (nodeX 36 * nodeX 21 + nodeF 36 * nodeF 21) := by
  have hp : Real.log ((94722263/200000000 : ℚ) : ℝ) ≤ ((-29894732169/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((105277737/200000000 : ℚ) : ℝ) ≤ ((-641715394259/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (94722263/200000000 : ℚ)) (a := (-29894732169/40000000000 : ℚ))
      (b := (-641715394259/1000000000000 : ℚ)) (t := (49390565060943/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_22 :
    Real.log 2 * nodeT 36 * nodeT 22 ≤
      Real.binEntropy (nodeX 36 * nodeX 22 + nodeF 36 * nodeF 22) := by
  have hp : Real.log ((237734019/500000000 : ℚ) : ℝ) ≤ ((-371727808459/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((262265981/500000000 : ℚ) : ℝ) ≤ ((-645248914963/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (237734019/500000000 : ℚ)) (a := (-371727808459/500000000000 : ℚ))
      (b := (-645248914963/1000000000000 : ℚ)) (t := (49469665053033/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_23 :
    Real.log 2 * nodeT 36 * nodeT 23 ≤
      Real.binEntropy (nodeX 36 * nodeX 23 + nodeF 36 * nodeF 23) := by
  have hp : Real.log ((119795371/250000000 : ℚ) : ℝ) ≤ ((-735675872323/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((130204629/250000000 : ℚ) : ℝ) ≤ ((-652353635721/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119795371/250000000 : ℚ)) (a := (-735675872323/1000000000000 : ℚ))
      (b := (-652353635721/1000000000000 : ℚ)) (t := (12402028759797/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_24 :
    Real.log 2 * nodeT 36 * nodeT 24 ≤
      Real.binEntropy (nodeX 36 * nodeX 24 + nodeF 36 * nodeF 24) := by
  have hp : Real.log ((48289493/100000000 : ℚ) : ℝ) ≤ ((-363978092611/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51710507/100000000 : ℚ) : ℝ) ≤ ((-131901838989/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48289493/100000000 : ℚ)) (a := (-363978092611/500000000000 : ℚ))
      (b := (-131901838989/200000000000 : ℚ)) (t := (99446960055303/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_25 :
    Real.log 2 * nodeT 36 * nodeT 25 ≤
      Real.binEntropy (nodeX 36 * nodeX 25 + nodeF 36 * nodeF 25) := by
  have hp : Real.log ((60826047/125000000 : ℚ) : ℝ) ≤ ((-36014781773/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((64173953/125000000 : ℚ) : ℝ) ≤ ((-666716325439/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (60826047/125000000 : ℚ)) (a := (-36014781773/50000000000 : ℚ))
      (b := (-666716325439/1000000000000 : ℚ)) (t := (49814065018593/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_26 :
    Real.log 2 * nodeT 36 * nodeT 26 ≤
      Real.binEntropy (nodeX 36 * nodeX 26 + nodeF 36 * nodeF 26) := by
  have hp : Real.log ((245160911/500000000 : ℚ) : ℝ) ≤ ((-712693323867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((254839089/500000000 : ℚ) : ℝ) ≤ ((-673975775969/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (245160911/500000000 : ℚ)) (a := (-712693323867/1000000000000 : ℚ))
      (b := (-673975775969/1000000000000 : ℚ)) (t := (49885565011443/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_27 :
    Real.log 2 * nodeT 36 * nodeT 27 ≤
      Real.binEntropy (nodeX 36 * nodeX 27 + nodeF 36 * nodeF 27) := by
  have hp : Real.log ((98435709/200000000 : ℚ) : ℝ) ≤ ((-88614216497/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101564291/200000000 : ℚ) : ℝ) ≤ ((-338812679857/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98435709/200000000 : ℚ)) (a := (-88614216497/125000000000 : ℚ))
      (b := (-338812679857/500000000000 : ℚ)) (t := (99829990017/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_28 :
    Real.log 2 * nodeT 36 * nodeT 28 ≤
      Real.binEntropy (nodeX 36 * nodeX 28 + nodeF 36 * nodeF 28) := by
  have hp : Real.log ((123508817/250000000 : ℚ) : ℝ) ≤ ((-705148371627/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((126491183/250000000 : ℚ) : ℝ) ≤ ((-27251532469/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (123508817/250000000 : ℚ)) (a := (-705148371627/1000000000000 : ℚ))
      (b := (-27251532469/40000000000 : ℚ)) (t := (49938405006159/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_29 :
    Real.log 2 * nodeT 36 * nodeT 29 ≤
      Real.binEntropy (nodeX 36 * nodeX 29 + nodeF 36 * nodeF 29) := by
  have hp : Real.log ((248874357/500000000 : ℚ) : ℝ) ≤ ((-43603744979/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((251125643/500000000 : ℚ) : ℝ) ≤ ((-688654714809/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (248874357/500000000 : ℚ)) (a := (-43603744979/62500000000 : ℚ))
      (b := (-688654714809/1000000000000 : ℚ)) (t := (9994929000507/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_30 :
    Real.log 2 * nodeT 36 * nodeT 30 ≤
      Real.binEntropy (nodeX 36 * nodeX 30 + nodeF 36 * nodeF 30) := by
  have hp : Real.log ((24933015390927/50000000000000 : ℚ) : ℝ) ≤ ((-347915080447/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25066984609073/50000000000000 : ℚ) : ℝ) ≤ ((-138094275869/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24933015390927/50000000000000 : ℚ)) (a := (-347915080447/500000000000 : ℚ))
      (b := (-138094275869/200000000000 : ℚ)) (t := (49989505001049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_31 :
    Real.log 2 * nodeT 36 * nodeT 31 ≤
      Real.binEntropy (nodeX 36 * nodeX 31 + nodeF 36 * nodeF 31) := by
  have hp : Real.log ((24947899796267/50000000000000 : ℚ) : ℝ) ≤ ((-86904170409/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25052100203733/50000000000000 : ℚ) : ℝ) ≤ ((-34553267047/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24947899796267/50000000000000 : ℚ)) (a := (-86904170409/125000000000 : ℚ))
      (b := (-34553267047/50000000000 : ℚ)) (t := (781189921881/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_32 :
    Real.log 2 * nodeT 36 * nodeT 32 ≤
      Real.binEntropy (nodeX 36 * nodeX 32 + nodeF 36 * nodeF 32) := by
  have hp : Real.log ((6240696398721/12500000000000 : ℚ) : ℝ) ≤ ((-694636865791/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6259303601279/12500000000000 : ℚ) : ℝ) ≤ ((-691659711183/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6240696398721/12500000000000 : ℚ)) (a := (-694636865791/1000000000000 : ℚ))
      (b := (-691659711183/1000000000000 : ℚ)) (t := (499989950001/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_33 :
    Real.log 2 * nodeT 36 * nodeT 33 ≤
      Real.binEntropy (nodeX 36 * nodeX 33 + nodeF 36 * nodeF 33) := by
  have hp : Real.log ((24970229190831/50000000000000 : ℚ) : ℝ) ≤ ((-694338722527/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25029770809169/50000000000000 : ℚ) : ℝ) ≤ ((-172989264167/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24970229190831/50000000000000 : ℚ)) (a := (-694338722527/1000000000000 : ℚ))
      (b := (-172989264167/250000000000 : ℚ)) (t := (49999585000041/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_34 :
    Real.log 2 * nodeT 36 * nodeT 34 ≤
      Real.binEntropy (nodeX 36 * nodeX 34 + nodeF 36 * nodeF 34) := by
  have hp : Real.log ((24977671393501/50000000000000 : ℚ) : ℝ) ≤ ((-694040723907/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25022328606499/50000000000000 : ℚ) : ℝ) ≤ ((-21632951091/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24977671393501/50000000000000 : ℚ)) (a := (-694040723907/1000000000000 : ℚ))
      (b := (-21632951091/31250000000 : ℚ)) (t := (49999865000013/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_35 :
    Real.log 2 * nodeT 36 * nodeT 35 ≤
      Real.binEntropy (nodeX 36 * nodeX 35 + nodeF 36 * nodeF 35) := by
  have hp : Real.log ((12496278596059/25000000000000 : ℚ) : ℝ) ≤ ((-693444937197/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12503721403941/25000000000000 : ℚ) : ℝ) ≤ ((-692849512549/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12496278596059/25000000000000 : ℚ)) (a := (-693444937197/1000000000000 : ℚ))
      (b := (-692849512549/1000000000000 : ℚ)) (t := (99999980000001/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_36_36 :
    Real.log 2 * nodeT 36 * nodeT 36 ≤
      Real.binEntropy (nodeX 36 * nodeX 36 + nodeF 36 * nodeF 36) := by
  have hp : Real.log ((12503720798729/25000000000000 : ℚ) : ℝ) ≤ ((-692849560951/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12496279201271/25000000000000 : ℚ) : ℝ) ≤ ((-138688977753/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12503720798729/25000000000000 : ℚ)) (a := (-692849560951/1000000000000 : ℚ))
      (b := (-138688977753/200000000000 : ℚ)) (t := (99999980000001/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_36 (j : ℕ) (hj : j ≤ 36) :
    Real.log 2 * nodeT 36 * nodeT j ≤
      Real.binEntropy (nodeX 36 * nodeX j + nodeF 36 * nodeF j) := by
  interval_cases j
  · exact pair_36_00
  · exact pair_36_01
  · exact pair_36_02
  · exact pair_36_03
  · exact pair_36_04
  · exact pair_36_05
  · exact pair_36_06
  · exact pair_36_07
  · exact pair_36_08
  · exact pair_36_09
  · exact pair_36_10
  · exact pair_36_11
  · exact pair_36_12
  · exact pair_36_13
  · exact pair_36_14
  · exact pair_36_15
  · exact pair_36_16
  · exact pair_36_17
  · exact pair_36_18
  · exact pair_36_19
  · exact pair_36_20
  · exact pair_36_21
  · exact pair_36_22
  · exact pair_36_23
  · exact pair_36_24
  · exact pair_36_25
  · exact pair_36_26
  · exact pair_36_27
  · exact pair_36_28
  · exact pair_36_29
  · exact pair_36_30
  · exact pair_36_31
  · exact pair_36_32
  · exact pair_36_33
  · exact pair_36_34
  · exact pair_36_35
  · exact pair_36_36

end Frankl.Certificate
