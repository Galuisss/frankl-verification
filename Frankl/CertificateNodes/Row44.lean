import Frankl.CertificateNodes.Row42

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_44_00 :
    Real.log 2 * nodeT 44 * nodeT 0 ≤
      Real.binEntropy (nodeX 44 * nodeX 0 + nodeF 44 * nodeF 0) := by
  have h : 0 ≤ nodeX 44 * nodeX 0 + nodeF 44 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 44 * nodeX 0 + nodeF 44 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_44_01 :
    Real.log 2 * nodeT 44 * nodeT 1 ≤
      Real.binEntropy (nodeX 44 * nodeX 1 + nodeF 44 * nodeF 1) := by
  have hp : Real.log ((16857/800000 : ℚ) : ℝ) ≤ ((-1929922863433/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((783143/800000 : ℚ) : ℝ) ≤ ((-10648208721/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/800000 : ℚ)) (a := (-1929922863433/500000000000 : ℚ))
      (b := (-10648208721/500000000000 : ℚ)) (t := (293812985339/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_02 :
    Real.log 2 * nodeT 44 * nodeT 2 ≤
      Real.binEntropy (nodeX 44 * nodeX 2 + nodeF 44 * nodeF 2) := by
  have hp : Real.log ((16857/400000 : ℚ) : ℝ) ≤ ((-1583349273153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((383143/400000 : ℚ) : ℝ) ≤ ((-21528129731/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/400000 : ℚ)) (a := (-1583349273153/500000000000 : ℚ))
      (b := (-21528129731/500000000000 : ℚ)) (t := (166220136359/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_03 :
    Real.log 2 * nodeT 44 * nodeT 3 ≤
      Real.binEntropy (nodeX 44 * nodeX 3 + nodeF 44 * nodeF 3) := by
  have hp : Real.log ((50571/800000 : ℚ) : ℝ) ≤ ((-1380616719099/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((749429/800000 : ℚ) : ℝ) ≤ ((-65300144429/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50571/800000 : ℚ)) (a := (-1380616719099/500000000000 : ℚ))
      (b := (-65300144429/1000000000000 : ℚ)) (t := (2977955195689/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_04 :
    Real.log 2 * nodeT 44 * nodeT 4 ≤
      Real.binEntropy (nodeX 44 * nodeX 4 + nodeF 44 * nodeF 4) := by
  have hp : Real.log ((16857/200000 : ℚ) : ℝ) ≤ ((-1236775682873/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((183143/200000 : ℚ) : ℝ) ≤ ((-11006262261/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/200000 : ℚ)) (a := (-1236775682873/500000000000 : ℚ))
      (b := (-11006262261/125000000000 : ℚ)) (t := (18773810126339/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_05 :
    Real.log 2 * nodeT 44 * nodeT 5 ≤
      Real.binEntropy (nodeX 44 * nodeX 5 + nodeF 44 * nodeF 5) := by
  have hp : Real.log ((16857/160000 : ℚ) : ℝ) ≤ ((-70325244201/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((143143/160000 : ℚ) : ℝ) ≤ ((-111329684637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/160000 : ℚ)) (a := (-70325244201/31250000000 : ℚ))
      (b := (-111329684637/1000000000000 : ℚ)) (t := (2794892403913/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_06 :
    Real.log 2 * nodeT 44 * nodeT 6 ≤
      Real.binEntropy (nodeX 44 * nodeX 6 + nodeF 44 * nodeF 6) := by
  have hp : Real.log ((50571/400000 : ℚ) : ℝ) ≤ ((-1034043128819/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((349429/400000 : ℚ) : ℝ) ≤ ((-135164153421/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50571/400000 : ℚ)) (a := (-1034043128819/500000000000 : ℚ))
      (b := (-135164153421/1000000000000 : ℚ)) (t := (12842979017953/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_07 :
    Real.log 2 * nodeT 44 * nodeT 7 ≤
      Real.binEntropy (nodeX 44 * nodeX 7 + nodeF 44 * nodeF 7) := by
  have hp : Real.log ((117999/800000 : ℚ) : ℝ) ≤ ((-1913935577811/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((682001/800000 : ℚ) : ℝ) ≤ ((-79790301773/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117999/800000 : ℚ)) (a := (-1913935577811/1000000000000 : ℚ))
      (b := (-79790301773/500000000000 : ℚ)) (t := (28779785109941/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_08 :
    Real.log 2 * nodeT 44 * nodeT 8 ≤
      Real.binEntropy (nodeX 44 * nodeX 8 + nodeF 44 * nodeF 8) := by
  have hp : Real.log ((16857/100000 : ℚ) : ℝ) ≤ ((-890202092593/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83143/100000 : ℚ) : ℝ) ≤ ((-184608169097/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/100000 : ℚ)) (a := (-890202092593/500000000000 : ℚ))
      (b := (-184608169097/1000000000000 : ℚ)) (t := (31538066952257/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_09 :
    Real.log 2 * nodeT 44 * nodeT 9 ≤
      Real.binEntropy (nodeX 44 * nodeX 9 + nodeF 44 * nodeF 9) := by
  have hp : Real.log ((151713/800000 : ℚ) : ℝ) ≤ ((-166262114953/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((648287/800000 : ℚ) : ℝ) ≤ ((-210278228129/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (151713/800000 : ℚ)) (a := (-166262114953/100000000000 : ℚ))
      (b := (-210278228129/1000000000000 : ℚ)) (t := (67677932738771/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_10 :
    Real.log 2 * nodeT 44 * nodeT 10 ≤
      Real.binEntropy (nodeX 44 * nodeX 10 + nodeF 44 * nodeF 10) := by
  have hp : Real.log ((16857/80000 : ℚ) : ℝ) ≤ ((-97328789617/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63143/80000 : ℚ) : ℝ) ≤ ((-236624639207/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/80000 : ℚ)) (a := (-97328789617/62500000000 : ℚ))
      (b := (-236624639207/1000000000000 : ℚ)) (t := (35948805978147/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_11 :
    Real.log 2 * nodeT 44 * nodeT 11 ≤
      Real.binEntropy (nodeX 44 * nodeX 11 + nodeF 44 * nodeF 11) := by
  have hp : Real.log ((185427/800000 : ℚ) : ℝ) ≤ ((-365487613517/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((614573/800000 : ℚ) : ℝ) ≤ ((-52736801989/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (185427/800000 : ℚ)) (a := (-365487613517/250000000000 : ℚ))
      (b := (-52736801989/200000000000 : ℚ)) (t := (75765222767993/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_12 :
    Real.log 2 * nodeT 44 * nodeT 12 ≤
      Real.binEntropy (nodeX 44 * nodeX 12 + nodeF 44 * nodeF 12) := by
  have hp : Real.log ((50571/200000 : ℚ) : ℝ) ≤ ((-687469538539/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149429/200000 : ℚ) : ℝ) ≤ ((-29149600291/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50571/200000 : ℚ)) (a := (-687469538539/500000000000 : ℚ))
      (b := (-29149600291/100000000000 : ℚ)) (t := (79304975867043/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_13 :
    Real.log 2 * nodeT 44 * nodeT 13 ≤
      Real.binEntropy (nodeX 44 * nodeX 13 + nodeF 44 * nodeF 13) := by
  have hp : Real.log ((219141/800000 : ℚ) : ℝ) ≤ ((-258979273881/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((580859/800000 : ℚ) : ℝ) ≤ ((-320103685291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (219141/800000 : ℚ)) (a := (-258979273881/200000000000 : ℚ))
      (b := (-320103685291/1000000000000 : ℚ)) (t := (41268329563603/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_14 :
    Real.log 2 * nodeT 44 * nodeT 14 ≤
      Real.binEntropy (nodeX 44 * nodeX 14 + nodeF 44 * nodeF 14) := by
  have hp : Real.log ((117999/400000 : ℚ) : ℝ) ≤ ((-1220788397251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((282001/400000 : ℚ) : ℝ) ≤ ((-349553930073/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117999/400000 : ℚ)) (a := (-1220788397251/1000000000000 : ℚ))
      (b := (-349553930073/1000000000000 : ℚ)) (t := (42738322982861/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_15 :
    Real.log 2 * nodeT 44 * nodeT 15 ≤
      Real.binEntropy (nodeX 44 * nodeX 15 + nodeF 44 * nodeF 15) := by
  have hp : Real.log ((50571/160000 : ℚ) : ℝ) ≤ ((-287948881441/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((109429/160000 : ℚ) : ℝ) ≤ ((-47487234763/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50571/160000 : ℚ)) (a := (-287948881441/250000000000 : ℚ))
      (b := (-47487234763/125000000000 : ℚ)) (t := (88138594208679/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_16 :
    Real.log 2 * nodeT 44 * nodeT 16 ≤
      Real.binEntropy (nodeX 44 * nodeX 16 + nodeF 44 * nodeF 16) := by
  have hp : Real.log ((16857/50000 : ℚ) : ℝ) ≤ ((-543628502313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33143/50000 : ℚ) : ℝ) ≤ ((-205595736239/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/50000 : ℚ)) (a := (-543628502313/500000000000 : ℚ))
      (b := (-205595736239/500000000000 : ℚ)) (t := (18106793049629/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_17 :
    Real.log 2 * nodeT 44 * nodeT 17 ≤
      Real.binEntropy (nodeX 44 * nodeX 17 + nodeF 44 * nodeF 17) := by
  have hp : Real.log ((286569/800000 : ℚ) : ℝ) ≤ ((-102663238281/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((513431/800000 : ℚ) : ℝ) ≤ ((-221748039641/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (286569/800000 : ℚ)) (a := (-102663238281/100000000000 : ℚ))
      (b := (-221748039641/500000000000 : ℚ)) (t := (92672433377599/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_18 :
    Real.log 2 * nodeT 44 * nodeT 18 ≤
      Real.binEntropy (nodeX 44 * nodeX 18 + nodeF 44 * nodeF 18) := by
  have hp : Real.log ((151713/400000 : ℚ) : ℝ) ≤ ((-96947396897/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((248287/400000 : ℚ) : ℝ) ≤ ((-238439605991/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (151713/400000 : ℚ)) (a := (-96947396897/100000000000 : ℚ))
      (b := (-238439605991/500000000000 : ℚ)) (t := (23640528854781/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_19 :
    Real.log 2 * nodeT 44 * nodeT 19 ≤
      Real.binEntropy (nodeX 44 * nodeX 19 + nodeF 44 * nodeF 19) := by
  have hp : Real.log ((320283/800000 : ℚ) : ℝ) ≤ ((-9154067477/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((479717/800000 : ℚ) : ℝ) ≤ ((-63926922621/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (320283/800000 : ℚ)) (a := (-9154067477/10000000000 : ℚ))
      (b := (-63926922621/125000000000 : ℚ)) (t := (19241970053911/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_20 :
    Real.log 2 * nodeT 44 * nodeT 20 ≤
      Real.binEntropy (nodeX 44 * nodeX 20 + nodeF 44 * nodeF 20) := by
  have hp : Real.log ((16857/40000 : ℚ) : ℝ) ≤ ((-3375443177/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23143/40000 : ℚ) : ℝ) ≤ ((-547187095113/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16857/40000 : ℚ)) (a := (-3375443177/3906250000 : ℚ))
      (b := (-547187095113/1000000000000 : ℚ)) (t := (19524271728227/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_21 :
    Real.log 2 * nodeT 44 * nodeT 21 ≤
      Real.binEntropy (nodeX 44 * nodeX 21 + nodeF 44 * nodeF 21) := by
  have hp : Real.log ((349083/800000 : ℚ) : ℝ) ≤ ((-207325502847/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((450917/800000 : ℚ) : ℝ) ≤ ((-22933137623/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (349083/800000 : ℚ)) (a := (-207325502847/250000000000 : ℚ))
      (b := (-22933137623/40000000000 : ℚ)) (t := (49310512825087/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_22 :
    Real.log 2 * nodeT 44 * nodeT 22 ≤
      Real.binEntropy (nodeX 44 * nodeX 22 + nodeF 44 * nodeF 22) := by
  have hp : Real.log ((878679/2000000 : ℚ) : ℝ) ≤ ((-102810352033/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1121321/2000000 : ℚ) : ℝ) ≤ ((-115727945197/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (878679/2000000 : ℚ)) (a := (-102810352033/125000000000 : ℚ))
      (b := (-115727945197/200000000000 : ℚ)) (t := (49389484611897/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_23 :
    Real.log 2 * nodeT 44 * nodeT 23 ≤
      Real.binEntropy (nodeX 44 * nodeX 23 + nodeF 44 * nodeF 23) := by
  have hp : Real.log ((445311/1000000 : ℚ) : ℝ) ≤ ((-202245591127/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((554689/1000000 : ℚ) : ℝ) ≤ ((-589347682653/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (445311/1000000 : ℚ)) (a := (-202245591127/250000000000 : ℚ))
      (b := (-589347682653/1000000000000 : ℚ)) (t := (12381927549573/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_24 :
    Real.log 2 * nodeT 44 * nodeT 24 ≤
      Real.binEntropy (nodeX 44 * nodeX 24 + nodeF 44 * nodeF 24) := by
  have hp : Real.log ((180513/400000 : ℚ) : ℝ) ≤ ((-198915437441/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((219487/400000 : ℚ) : ℝ) ≤ ((-18755360683/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (180513/400000 : ℚ)) (a := (-198915437441/250000000000 : ℚ))
      (b := (-18755360683/31250000000 : ℚ)) (t := (99285776406327/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_25 :
    Real.log 2 * nodeT 44 * nodeT 25 ≤
      Real.binEntropy (nodeX 44 * nodeX 25 + nodeF 44 * nodeF 25) := by
  have hp : Real.log ((228627/500000 : ℚ) : ℝ) ≤ ((-195629060949/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((271373/500000 : ℚ) : ℝ) ≤ ((-611113840123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (228627/500000 : ℚ)) (a := (-195629060949/250000000000 : ℚ))
      (b := (-611113840123/1000000000000 : ℚ)) (t := (49733326373937/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_26 :
    Real.log 2 * nodeT 44 * nodeT 26 ≤
      Real.binEntropy (nodeX 44 * nodeX 26 + nodeF 44 * nodeF 26) := by
  have hp : Real.log ((926451/2000000 : ℚ) : ℝ) ≤ ((-384770651211/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1073549/2000000 : ℚ) : ℝ) ≤ ((-24887087927/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (926451/2000000 : ℚ)) (a := (-384770651211/500000000000 : ℚ))
      (b := (-24887087927/40000000000 : ℚ)) (t := (49804710479587/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_27 :
    Real.log 2 * nodeT 44 * nodeT 27 ≤
      Real.binEntropy (nodeX 44 * nodeX 27 + nodeF 44 * nodeF 27) := by
  have hp : Real.log ((372969/800000 : ℚ) : ℝ) ≤ ((-381558210697/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((427031/800000 : ℚ) : ℝ) ≤ ((-627755117539/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (372969/800000 : ℚ)) (a := (-381558210697/500000000000 : ℚ))
      (b := (-627755117539/1000000000000 : ℚ)) (t := (99668185553/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_28 :
    Real.log 2 * nodeT 44 * nodeT 28 ≤
      Real.binEntropy (nodeX 44 * nodeX 28 + nodeF 44 * nodeF 28) := by
  have hp : Real.log ((469197/1000000 : ℚ) : ℝ) ≤ ((-378366278041/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((530803/1000000 : ℚ) : ℝ) ≤ ((-63336432469/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (469197/1000000 : ℚ)) (a := (-378366278041/500000000000 : ℚ))
      (b := (-63336432469/100000000000 : ℚ)) (t := (49857464831231/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_29 :
    Real.log 2 * nodeT 44 * nodeT 29 ≤
      Real.binEntropy (nodeX 44 * nodeX 29 + nodeF 44 * nodeF 29) := by
  have hp : Real.log ((950337/2000000 : ℚ) : ℝ) ≤ ((-372042900503/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1049663/2000000 : ℚ) : ℝ) ≤ ((-161169505071/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (950337/2000000 : ℚ)) (a := (-372042900503/500000000000 : ℚ))
      (b := (-161169505071/250000000000 : ℚ)) (t := (9978729217963/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_30 :
    Real.log 2 * nodeT 44 * nodeT 30 ≤
      Real.binEntropy (nodeX 44 * nodeX 30 + nodeF 44 * nodeF 30) := by
  have hp : Real.log ((95980951107/200000000000 : ℚ) : ℝ) ≤ ((-367083810367/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((104019048893/200000000000 : ℚ) : ℝ) ≤ ((-653743321743/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (95980951107/200000000000 : ℚ)) (a := (-367083810367/500000000000 : ℚ))
      (b := (-653743321743/1000000000000 : ℚ)) (t := (49908482003241/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_31 :
    Real.log 2 * nodeT 44 * nodeT 31 ≤
      Real.binEntropy (nodeX 44 * nodeX 31 + nodeF 44 * nodeF 31) := by
  have hp : Real.log ((96874072047/200000000000 : ℚ) : ℝ) ≤ ((-724905457787/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((103125927953/200000000000 : ℚ) : ℝ) ≤ ((-331183261799/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (96874072047/200000000000 : ℚ)) (a := (-724905457787/1000000000000 : ℚ))
      (b := (-331183261799/500000000000 : ℚ)) (t := (779923769129/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_32 :
    Real.log 2 * nodeT 44 * nodeT 32 ≤
      Real.binEntropy (nodeX 44 * nodeX 32 + nodeF 44 * nodeF 32) := by
  have hp : Real.log ((24441798861/50000000000 : ℚ) : ℝ) ≤ ((-715728270679/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25558201139/50000000000 : ℚ) : ℝ) ≤ ((-134212951273/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24441798861/50000000000 : ℚ)) (a := (-715728270679/1000000000000 : ℚ))
      (b := (-134212951273/200000000000 : ℚ)) (t := (499179566209/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_33 :
    Real.log 2 * nodeT 44 * nodeT 33 ≤
      Real.binEntropy (nodeX 44 * nodeX 33 + nodeF 44 * nodeF 33) := by
  have hp : Real.log ((98213758371/200000000000 : ℚ) : ℝ) ≤ ((-711171055387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101786241629/200000000000 : ℚ) : ℝ) ≤ ((-337721211277/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98213758371/200000000000 : ℚ)) (a := (-711171055387/1000000000000 : ℚ))
      (b := (-337721211277/500000000000 : ℚ)) (t := (49918545664569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_34 :
    Real.log 2 * nodeT 44 * nodeT 34 ≤
      Real.binEntropy (nodeX 44 * nodeX 34 + nodeF 44 * nodeF 34) := by
  have hp : Real.log ((98660318841/200000000000 : ℚ) : ℝ) ≤ ((-706634539029/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101339681159/200000000000 : ℚ) : ℝ) ≤ ((-42489957047/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98660318841/200000000000 : ℚ)) (a := (-706634539029/1000000000000 : ℚ))
      (b := (-42489957047/62500000000 : ℚ)) (t := (49918825210717/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_35 :
    Real.log 2 * nodeT 44 * nodeT 35 ≤
      Real.binEntropy (nodeX 44 * nodeX 35 + nodeF 44 * nodeF 35) := by
  have hp : Real.log ((49776721119/100000000000 : ℚ) : ℝ) ≤ ((-697622758651/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50223278881/100000000000 : ℚ) : ℝ) ≤ ((-172172886011/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49776721119/100000000000 : ℚ)) (a := (-697622758651/1000000000000 : ℚ))
      (b := (-172172886011/250000000000 : ℚ)) (t := (99837900016209/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_36 :
    Real.log 2 * nodeT 44 * nodeT 36 ≤
      Real.binEntropy (nodeX 44 * nodeX 36 + nodeF 44 * nodeF 36) := by
  have hp : Real.log ((50223281589/100000000000 : ℚ) : ℝ) ≤ ((-5509531921/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49776718411/100000000000 : ℚ) : ℝ) ≤ ((-348811406527/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50223281589/100000000000 : ℚ)) (a := (-5509531921/8000000000 : ℚ))
      (b := (-348811406527/500000000000 : ℚ)) (t := (99837900016209/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_37 :
    Real.log 2 * nodeT 44 * nodeT 37 ≤
      Real.binEntropy (nodeX 44 * nodeX 37 + nodeF 44 * nodeF 37) := by
  have hp : Real.log ((4053587463/8000000000 : ℚ) : ℝ) ≤ ((-169959814827/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3946412537/8000000000 : ℚ) : ℝ) ≤ ((-28265383757/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4053587463/8000000000 : ℚ)) (a := (-169959814827/250000000000 : ℚ))
      (b := (-28265383757/40000000000 : ℚ)) (t := (49918825210717/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_38 :
    Real.log 2 * nodeT 44 * nodeT 38 ≤
      Real.binEntropy (nodeX 44 * nodeX 38 + nodeF 44 * nodeF 38) := by
  have hp : Real.log ((25558202493/50000000000 : ℚ) : ℝ) ≤ ((-167766175847/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24441797507/50000000000 : ℚ) : ℝ) ≤ ((-178932081519/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25558202493/50000000000 : ℚ)) (a := (-167766175847/250000000000 : ℚ))
      (b := (-178932081519/250000000000 : ℚ)) (t := (499179566209/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_39 :
    Real.log 2 * nodeT 44 * nodeT 39 ≤
      Real.binEntropy (nodeX 44 * nodeX 39 + nodeF 44 * nodeF 39) := by
  have hp : Real.log ((51339685221/100000000000 : ℚ) : ℝ) ≤ ((-666706141823/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48660314779/100000000000 : ℚ) : ℝ) ≤ ((-360153189851/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51339685221/100000000000 : ℚ)) (a := (-666706141823/1000000000000 : ℚ))
      (b := (-360153189851/500000000000 : ℚ)) (t := (19966753345347/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_40 :
    Real.log 2 * nodeT 44 * nodeT 40 ≤
      Real.binEntropy (nodeX 44 * nodeX 40 + nodeF 44 * nodeF 40) := by
  have hp : Real.log ((103125933369/200000000000 : ℚ) : ℝ) ≤ ((-16559161777/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((96874066631/200000000000 : ℚ) : ℝ) ≤ ((-362452756847/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (103125933369/200000000000 : ℚ)) (a := (-16559161777/25000000000 : ℚ))
      (b := (-362452756847/500000000000 : ℚ)) (t := (779923769129/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_41 :
    Real.log 2 * nodeT 44 * nodeT 41 ≤
      Real.binEntropy (nodeX 44 * nodeX 41 + nodeF 44 * nodeF 41) := by
  have hp : Real.log ((104019054309/200000000000 : ℚ) : ℝ) ≤ ((-26149730787/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95980945691/200000000000 : ℚ) : ℝ) ≤ ((-367083838581/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (104019054309/200000000000 : ℚ)) (a := (-26149730787/40000000000 : ℚ))
      (b := (-367083838581/500000000000 : ℚ)) (t := (49908482003241/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_42 :
    Real.log 2 * nodeT 44 * nodeT 42 ≤
      Real.binEntropy (nodeX 44 * nodeX 42 + nodeF 44 * nodeF 42) := by
  have hp : Real.log ((52456088853/100000000000 : ℚ) : ℝ) ≤ ((-645193769167/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47543911147/100000000000 : ℚ) : ℝ) ≤ ((-37175822839/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (52456088853/100000000000 : ℚ)) (a := (-645193769167/1000000000000 : ℚ))
      (b := (-37175822839/50000000000 : ℚ)) (t := (99791155906747/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_43 :
    Real.log 2 * nodeT 44 * nodeT 43 ≤
      Real.binEntropy (nodeX 44 * nodeX 43 + nodeF 44 * nodeF 43) := by
  have hp : Real.log ((105805301103/200000000000 : ℚ) : ℝ) ≤ ((-79589592929/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((94194698897/200000000000 : ℚ) : ℝ) ≤ ((-188238365381/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (105805301103/200000000000 : ℚ)) (a := (-79589592929/125000000000 : ℚ))
      (b := (-188238365381/250000000000 : ℚ)) (t := (49873339058921/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_44_44 :
    Real.log 2 * nodeT 44 * nodeT 44 ≤
      Real.binEntropy (nodeX 44 * nodeX 44 + nodeF 44 * nodeF 44) := by
  have hp : Real.log ((213396849/400000000 : ℚ) : ℝ) ≤ ((-157077743511/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((186603151/400000000 : ℚ) : ℝ) ≤ ((-381240186223/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (213396849/400000000 : ℚ)) (a := (-157077743511/250000000000 : ℚ))
      (b := (-381240186223/500000000000 : ℚ)) (t := (99676082731681/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_44 (j : ℕ) (hj : j ≤ 44) :
    Real.log 2 * nodeT 44 * nodeT j ≤
      Real.binEntropy (nodeX 44 * nodeX j + nodeF 44 * nodeF j) := by
  interval_cases j
  · exact pair_44_00
  · exact pair_44_01
  · exact pair_44_02
  · exact pair_44_03
  · exact pair_44_04
  · exact pair_44_05
  · exact pair_44_06
  · exact pair_44_07
  · exact pair_44_08
  · exact pair_44_09
  · exact pair_44_10
  · exact pair_44_11
  · exact pair_44_12
  · exact pair_44_13
  · exact pair_44_14
  · exact pair_44_15
  · exact pair_44_16
  · exact pair_44_17
  · exact pair_44_18
  · exact pair_44_19
  · exact pair_44_20
  · exact pair_44_21
  · exact pair_44_22
  · exact pair_44_23
  · exact pair_44_24
  · exact pair_44_25
  · exact pair_44_26
  · exact pair_44_27
  · exact pair_44_28
  · exact pair_44_29
  · exact pair_44_30
  · exact pair_44_31
  · exact pair_44_32
  · exact pair_44_33
  · exact pair_44_34
  · exact pair_44_35
  · exact pair_44_36
  · exact pair_44_37
  · exact pair_44_38
  · exact pair_44_39
  · exact pair_44_40
  · exact pair_44_41
  · exact pair_44_42
  · exact pair_44_43
  · exact pair_44_44

end Frankl.Certificate
