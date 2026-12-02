import Frankl.CertificateNodes.Row15

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_17_00 :
    Real.log 2 * nodeT 17 * nodeT 0 ≤
      Real.binEntropy (nodeX 17 * nodeX 0 + nodeF 17 * nodeF 0) := by
  have h : 0 ≤ nodeX 17 * nodeX 0 + nodeF 17 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 17 * nodeX 0 + nodeF 17 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_17_01 :
    Real.log 2 * nodeT 17 * nodeT 1 ≤
      Real.binEntropy (nodeX 17 * nodeX 1 + nodeF 17 * nodeF 1) := by
  have hp : Real.log ((17/800 : ℚ) : ℝ) ≤ ((-481424797951/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((783/800 : ℚ) : ℝ) ≤ ((-10739515837/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/800 : ℚ)) (a := (-481424797951/125000000000 : ℚ))
      (b := (-10739515837/500000000000 : ℚ)) (t := (273168482981/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_02 :
    Real.log 2 * nodeT 17 * nodeT 2 ≤
      Real.binEntropy (nodeX 17 * nodeX 2 + nodeF 17 * nodeF 2) := by
  have hp : Real.log ((17/400 : ℚ) : ℝ) ≤ ((-394781400381/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((383/400 : ℚ) : ℝ) ≤ ((-10857389481/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/400 : ℚ)) (a := (-394781400381/125000000000 : ℚ))
      (b := (-10857389481/250000000000 : ℚ)) (t := (154540829561/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_03 :
    Real.log 2 * nodeT 17 * nodeT 3 ≤
      Real.binEntropy (nodeX 17 * nodeX 3 + nodeF 17 * nodeF 3) := by
  have hp : Real.log ((51/800 : ℚ) : ℝ) ≤ ((-137639304747/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((749/800 : ℚ) : ℝ) ≤ ((-65872744147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/800 : ℚ)) (a := (-137639304747/50000000000 : ℚ))
      (b := (-65872744147/1000000000000 : ℚ)) (t := (2768711880631/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_04 :
    Real.log 2 * nodeT 17 * nodeT 4 ≤
      Real.binEntropy (nodeX 17 * nodeX 4 + nodeF 17 * nodeF 4) := by
  have hp : Real.log ((17/200 : ℚ) : ℝ) ≤ ((-308138002811/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((183/200 : ℚ) : ℝ) ≤ ((-88831213703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/200 : ℚ)) (a := (-308138002811/125000000000 : ℚ))
      (b := (-88831213703/1000000000000 : ℚ)) (t := (17454685421981/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_05 :
    Real.log 2 * nodeT 17 * nodeT 5 ≤
      Real.binEntropy (nodeX 17 * nodeX 5 + nodeF 17 * nodeF 5) := by
  have hp : Real.log ((17/160 : ℚ) : ℝ) ≤ ((-1120980235587/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((143/160 : ℚ) : ℝ) ≤ ((-11232918497/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/160 : ℚ)) (a := (-1120980235587/500000000000 : ℚ))
      (b := (-11232918497/100000000000 : ℚ)) (t := (2598511829527/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_06 :
    Real.log 2 * nodeT 17 * nodeT 6 ≤
      Real.binEntropy (nodeX 17 * nodeX 6 + nodeF 17 * nodeF 6) := by
  have hp : Real.log ((51/400 : ℚ) : ℝ) ≤ ((-102981945719/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((349/400 : ℚ) : ℝ) ≤ ((-68196312451/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/400 : ℚ)) (a := (-102981945719/50000000000 : ℚ))
      (b := (-68196312451/500000000000 : ℚ)) (t := (11940578770687/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_07 :
    Real.log 2 * nodeT 17 * nodeT 7 ≤
      Real.binEntropy (nodeX 17 * nodeX 7 + nodeF 17 * nodeF 7) := by
  have hp : Real.log ((119/800 : ℚ) : ℝ) ≤ ((-1905488234553/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((681/800 : ℚ) : ℝ) ≤ ((-32209884303/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/800 : ℚ)) (a := (-1905488234553/1000000000000 : ℚ))
      (b := (-32209884303/200000000000 : ℚ)) (t := (26757599668139/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_08 :
    Real.log 2 * nodeT 17 * nodeT 8 ≤
      Real.binEntropy (nodeX 17 * nodeX 8 + nodeF 17 * nodeF 8) := by
  have hp : Real.log ((17/100 : ℚ) : ℝ) ≤ ((-221494605241/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83/100 : ℚ) : ℝ) ≤ ((-46582394547/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/100 : ℚ)) (a := (-221494605241/125000000000 : ℚ))
      (b := (-46582394547/250000000000 : ℚ)) (t := (29322073343903/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_09 :
    Real.log 2 * nodeT 17 * nodeT 9 ≤
      Real.binEntropy (nodeX 17 * nodeX 9 + nodeF 17 * nodeF 9) := by
  have hp : Real.log ((153/800 : ℚ) : ℝ) ≤ ((-25846465723/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((647/800 : ℚ) : ℝ) ≤ ((-53066358291/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/800 : ℚ)) (a := (-25846465723/15625000000 : ℚ))
      (b := (-53066358291/250000000000 : ℚ)) (t := (62922604309709/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_10 :
    Real.log 2 * nodeT 17 * nodeT 10 ≤
      Real.binEntropy (nodeX 17 * nodeX 10 + nodeF 17 * nodeF 10) := by
  have hp : Real.log ((17/80 : ℚ) : ℝ) ≤ ((-774406645307/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63/80 : ℚ) : ℝ) ≤ ((-238891908279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/80 : ℚ)) (a := (-774406645307/500000000000 : ℚ))
      (b := (-238891908279/1000000000000 : ℚ)) (t := (33422895801213/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_11 :
    Real.log 2 * nodeT 17 * nodeT 11 ≤
      Real.binEntropy (nodeX 17 * nodeX 11 + nodeF 17 * nodeF 11) := by
  have hp : Real.log ((187/800 : ℚ) : ℝ) ≤ ((-145350311081/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((613/800 : ℚ) : ℝ) ≤ ((-16640424483/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (187/800 : ℚ)) (a := (-145350311081/100000000000 : ℚ))
      (b := (-16640424483/62500000000 : ℚ)) (t := (70441648255847/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_12 :
    Real.log 2 * nodeT 17 * nodeT 12 ≤
      Real.binEntropy (nodeX 17 * nodeX 12 + nodeF 17 * nodeF 12) := by
  have hp : Real.log ((51/200 : ℚ) : ℝ) ≤ ((-68324586691/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149/200 : ℚ) : ℝ) ≤ ((-294371060599/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/200 : ℚ)) (a := (-68324586691/50000000000 : ℚ))
      (b := (-294371060599/1000000000000 : ℚ)) (t := (73732683820797/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_13 :
    Real.log 2 * nodeT 17 * nodeT 13 ≤
      Real.binEntropy (nodeX 17 * nodeX 13 + nodeF 17 * nodeF 13) := by
  have hp : Real.log ((221/800 : ℚ) : ℝ) ≤ ((-1286449026147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((579/800 : ℚ) : ℝ) ≤ ((-323309250091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (221/800 : ℚ)) (a := (-1286449026147/1000000000000 : ℚ))
      (b := (-323309250091/1000000000000 : ℚ)) (t := (38368647897037/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_14 :
    Real.log 2 * nodeT 17 * nodeT 14 ≤
      Real.binEntropy (nodeX 17 * nodeX 14 + nodeF 17 * nodeF 14) := by
  have hp : Real.log ((119/400 : ℚ) : ℝ) ≤ ((-1212341053993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((281/400 : ℚ) : ℝ) ≤ ((-353109877771/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/400 : ℚ)) (a := (-1212341053993/1000000000000 : ℚ))
      (b := (-353109877771/1000000000000 : ℚ)) (t := (39735353564819/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_15 :
    Real.log 2 * nodeT 17 * nodeT 15 ≤
      Real.binEntropy (nodeX 17 * nodeX 15 + nodeF 17 * nodeF 15) := by
  have hp : Real.log ((51/160 : ℚ) : ℝ) ≤ ((-571674091253/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((109/160 : ℚ) : ℝ) ≤ ((-383825933001/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/160 : ℚ)) (a := (-571674091253/500000000000 : ℚ))
      (b := (-383825933001/1000000000000 : ℚ)) (t := (81945615998841/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_16 :
    Real.log 2 * nodeT 17 * nodeT 16 ≤
      Real.binEntropy (nodeX 17 * nodeX 16 + nodeF 17 * nodeF 16) := by
  have hp : Real.log ((17/50 : ℚ) : ℝ) ≤ ((-134851207671/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33/50 : ℚ) : ℝ) ≤ ((-207757721979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/50 : ℚ)) (a := (-134851207671/125000000000 : ℚ))
      (b := (-207757721979/500000000000 : ℚ)) (t := (16834535693891/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_17_17 :
    Real.log 2 * nodeT 17 * nodeT 17 ≤
      Real.binEntropy (nodeX 17 * nodeX 17 + nodeF 17 * nodeF 17) := by
  have hp : Real.log ((289/800 : ℚ) : ℝ) ≤ ((-15909141243/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((511/800 : ℚ) : ℝ) ≤ ((-448242137461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (289/800 : ℚ)) (a := (-15909141243/15625000000 : ℚ))
      (b := (-448242137461/1000000000000 : ℚ)) (t := (86160889079521/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_17 (j : ℕ) (hj : j ≤ 17) :
    Real.log 2 * nodeT 17 * nodeT j ≤
      Real.binEntropy (nodeX 17 * nodeX j + nodeF 17 * nodeF j) := by
  interval_cases j
  · exact pair_17_00
  · exact pair_17_01
  · exact pair_17_02
  · exact pair_17_03
  · exact pair_17_04
  · exact pair_17_05
  · exact pair_17_06
  · exact pair_17_07
  · exact pair_17_08
  · exact pair_17_09
  · exact pair_17_10
  · exact pair_17_11
  · exact pair_17_12
  · exact pair_17_13
  · exact pair_17_14
  · exact pair_17_15
  · exact pair_17_16
  · exact pair_17_17

end Frankl.Certificate
