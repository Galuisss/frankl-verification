import Frankl.CertificateNodes.Row31

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_33_00 :
    Real.log 2 * nodeT 33 * nodeT 0 ≤
      Real.binEntropy (nodeX 33 * nodeX 0 + nodeF 33 * nodeF 0) := by
  have h : 0 ≤ nodeX 33 * nodeX 0 + nodeF 33 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 33 * nodeX 0 + nodeF 33 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_33_01 :
    Real.log 2 * nodeT 33 * nodeT 1 ≤
      Real.binEntropy (nodeX 33 * nodeX 1 + nodeF 33 * nodeF 1) := by
  have hp : Real.log ((9593003/400000000 : ℚ) : ℝ) ≤ ((-3730430568541/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((390406997/400000000 : ℚ) : ℝ) ≤ ((-24274770083/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/400000000 : ℚ)) (a := (-3730430568541/1000000000000 : ℚ))
      (b := (-24274770083/1000000000000 : ℚ)) (t := (147143793411/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_02 :
    Real.log 2 * nodeT 33 * nodeT 2 ≤
      Real.binEntropy (nodeX 33 * nodeX 2 + nodeF 33 * nodeF 2) := by
  have hp : Real.log ((9593003/200000000 : ℚ) : ℝ) ≤ ((-3037283387981/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((190406997/200000000 : ℚ) : ℝ) ≤ ((-49153495913/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/200000000 : ℚ)) (a := (-3037283387981/1000000000000 : ℚ))
      (b := (-49153495913/1000000000000 : ℚ)) (t := (83244317391/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_03 :
    Real.log 2 * nodeT 33 * nodeT 3 ≤
      Real.binEntropy (nodeX 33 * nodeX 3 + nodeF 33 * nodeF 3) := by
  have hp : Real.log ((28779009/400000000 : ℚ) : ℝ) ≤ ((-2631818279873/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371220991/400000000 : ℚ) : ℝ) ≤ ((-74666998761/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28779009/400000000 : ℚ)) (a := (-2631818279873/1000000000000 : ℚ))
      (b := (-74666998761/1000000000000 : ℚ)) (t := (1491382770561/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_04 :
    Real.log 2 * nodeT 33 * nodeT 4 ≤
      Real.binEntropy (nodeX 33 * nodeX 4 + nodeF 33 * nodeF 4) := by
  have hp : Real.log ((9593003/100000000 : ℚ) : ℝ) ≤ ((-2344136207421/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((90406997/100000000 : ℚ) : ℝ) ≤ ((-100848521139/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/100000000 : ℚ)) (a := (-2344136207421/1000000000000 : ℚ))
      (b := (-100848521139/1000000000000 : ℚ)) (t := (9402067902411/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_05 :
    Real.log 2 * nodeT 33 * nodeT 5 ≤
      Real.binEntropy (nodeX 33 * nodeX 5 + nodeF 33 * nodeF 5) := by
  have hp : Real.log ((9593003/80000000 : ℚ) : ℝ) ≤ ((-2120992656107/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70406997/80000000 : ℚ) : ℝ) ≤ ((-127733987241/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/80000000 : ℚ)) (a := (-2120992656107/1000000000000 : ℚ))
      (b := (-127733987241/1000000000000 : ℚ)) (t := (1399703522337/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_06 :
    Real.log 2 * nodeT 33 * nodeT 6 ≤
      Real.binEntropy (nodeX 33 * nodeX 6 + nodeF 33 * nodeF 6) := by
  have hp : Real.log ((28779009/200000000 : ℚ) : ℝ) ≤ ((-1938671099313/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((171220991/200000000 : ℚ) : ℝ) ≤ ((-38840574843/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28779009/200000000 : ℚ)) (a := (-1938671099313/1000000000000 : ℚ))
      (b := (-38840574843/250000000000 : ℚ)) (t := (6431862258297/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_07 :
    Real.log 2 * nodeT 33 * nodeT 7 ≤
      Real.binEntropy (nodeX 33 * nodeX 7 + nodeF 33 * nodeF 7) := by
  have hp : Real.log ((67151021/400000000 : ℚ) : ℝ) ≤ ((-356904083897/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((332848979/400000000 : ℚ) : ℝ) ≤ ((-18377567651/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (67151021/400000000 : ℚ)) (a := (-356904083897/200000000000 : ℚ))
      (b := (-18377567651/100000000000 : ℚ)) (t := (14413136811309/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_08 :
    Real.log 2 * nodeT 33 * nodeT 8 ≤
      Real.binEntropy (nodeX 33 * nodeX 8 + nodeF 33 * nodeF 8) := by
  have hp : Real.log ((9593003/50000000 : ℚ) : ℝ) ≤ ((-1650989026861/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((40406997/50000000 : ℚ) : ℝ) ≤ ((-13313752649/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/50000000 : ℚ)) (a := (-1650989026861/1000000000000 : ℚ))
      (b := (-13313752649/62500000000 : ℚ)) (t := (15794505483993/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_09 :
    Real.log 2 * nodeT 33 * nodeT 9 ≤
      Real.binEntropy (nodeX 33 * nodeX 9 + nodeF 33 * nodeF 9) := by
  have hp : Real.log ((86337027/400000000 : ℚ) : ℝ) ≤ ((-383301497801/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((313662973/400000000 : ℚ) : ℝ) ≤ ((-243145472027/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (86337027/400000000 : ℚ)) (a := (-383301497801/250000000000 : ℚ))
      (b := (-243145472027/1000000000000 : ℚ)) (t := (33893627069979/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_10 :
    Real.log 2 * nodeT 33 * nodeT 10 ≤
      Real.binEntropy (nodeX 33 * nodeX 10 + nodeF 33 * nodeF 10) := by
  have hp : Real.log ((9593003/40000000 : ℚ) : ℝ) ≤ ((-1427845475547/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((30406997/40000000 : ℚ) : ℝ) ≤ ((-68551676927/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/40000000 : ℚ)) (a := (-1427845475547/1000000000000 : ℚ))
      (b := (-68551676927/250000000000 : ℚ)) (t := (18003437370603/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_11 :
    Real.log 2 * nodeT 33 * nodeT 11 ≤
      Real.binEntropy (nodeX 33 * nodeX 11 + nodeF 33 * nodeF 11) := by
  have hp : Real.log ((105523033/400000000 : ℚ) : ℝ) ≤ ((-666267647871/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((294476967/400000000 : ℚ) : ℝ) ≤ ((-153131878799/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (105523033/400000000 : ℚ)) (a := (-666267647871/500000000000 : ℚ))
      (b := (-153131878799/500000000000 : ℚ)) (t := (37943803858257/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_12 :
    Real.log 2 * nodeT 33 * nodeT 12 ≤
      Real.binEntropy (nodeX 33 * nodeX 12 + nodeF 33 * nodeF 12) := by
  have hp : Real.log ((28779009/100000000 : ℚ) : ℝ) ≤ ((-1245523918753/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71220991/100000000 : ℚ) : ℝ) ≤ ((-339382593601/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28779009/100000000 : ℚ)) (a := (-1245523918753/1000000000000 : ℚ))
      (b := (-339382593601/1000000000000 : ℚ)) (t := (39716539321707/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_13 :
    Real.log 2 * nodeT 33 * nodeT 13 ≤
      Real.binEntropy (nodeX 33 * nodeX 13 + nodeF 33 * nodeF 13) := by
  have hp : Real.log ((124709039/400000000 : ℚ) : ℝ) ≤ ((-1165481211079/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((275290961/400000000 : ℚ) : ℝ) ≤ ((-1459515503/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (124709039/400000000 : ℚ)) (a := (-1165481211079/1000000000000 : ℚ))
      (b := (-1459515503/3906250000 : ℚ)) (t := (20667495525147/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_14 :
    Real.log 2 * nodeT 33 * nodeT 14 ≤
      Real.binEntropy (nodeX 33 * nodeX 14 + nodeF 33 * nodeF 14) := by
  have hp : Real.log ((67151021/200000000 : ℚ) : ℝ) ≤ ((-43654929557/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((132848979/200000000 : ℚ) : ℝ) ≤ ((-25569023733/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (67151021/200000000 : ℚ)) (a := (-43654929557/40000000000 : ℚ))
      (b := (-25569023733/62500000000 : ℚ)) (t := (21403679488389/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_15 :
    Real.log 2 * nodeT 33 * nodeT 15 ≤
      Real.binEntropy (nodeX 33 * nodeX 15 + nodeF 33 * nodeF 15) := by
  have hp : Real.log ((28779009/80000000 : ℚ) : ℝ) ≤ ((-511190183719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51220991/80000000 : ℚ) : ℝ) ≤ ((-17835088247/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28779009/80000000 : ℚ)) (a := (-511190183719/500000000000 : ℚ))
      (b := (-17835088247/40000000000 : ℚ)) (t := (44140483045071/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_16 :
    Real.log 2 * nodeT 33 * nodeT 16 ≤
      Real.binEntropy (nodeX 33 * nodeX 16 + nodeF 33 * nodeF 16) := by
  have hp : Real.log ((9593003/25000000 : ℚ) : ℝ) ≤ ((-957841846301/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15406997/25000000 : ℚ) : ℝ) ≤ ((-242027033991/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/25000000 : ℚ)) (a := (-957841846301/1000000000000 : ℚ))
      (b := (-242027033991/500000000000 : ℚ)) (t := (9068020641621/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_17 :
    Real.log 2 * nodeT 33 * nodeT 17 ≤
      Real.binEntropy (nodeX 33 * nodeX 17 + nodeF 33 * nodeF 17) := by
  have hp : Real.log ((163081051/400000000 : ℚ) : ℝ) ≤ ((-224304306121/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((236918949/400000000 : ℚ) : ℝ) ≤ ((-261873225901/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (163081051/400000000 : ℚ)) (a := (-224304306121/250000000000 : ℚ))
      (b := (-261873225901/500000000000 : ℚ)) (t := (46411064426151/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_18 :
    Real.log 2 * nodeT 33 * nodeT 18 ≤
      Real.binEntropy (nodeX 33 * nodeX 18 + nodeF 33 * nodeF 18) := by
  have hp : Real.log ((86337027/200000000 : ℚ) : ℝ) ≤ ((-168011762129/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((113662973/200000000 : ℚ) : ℝ) ≤ ((-282539837029/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (86337027/200000000 : ℚ)) (a := (-168011762129/200000000000 : ℚ))
      (b := (-282539837029/500000000000 : ℚ)) (t := (11839357916469/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_19 :
    Real.log 2 * nodeT 33 * nodeT 19 ≤
      Real.binEntropy (nodeX 33 * nodeX 19 + nodeF 33 * nodeF 19) := by
  have hp : Real.log ((182267057/400000000 : ℚ) : ℝ) ≤ ((-392995794687/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((217732943/400000000 : ℚ) : ℝ) ≤ ((-608195267391/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (182267057/400000000 : ℚ)) (a := (-392995794687/500000000000 : ℚ))
      (b := (-608195267391/1000000000000 : ℚ)) (t := (9636525979839/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_20 :
    Real.log 2 * nodeT 33 * nodeT 20 ≤
      Real.binEntropy (nodeX 33 * nodeX 20 + nodeF 33 * nodeF 20) := by
  have hp : Real.log ((9593003/20000000 : ℚ) : ℝ) ≤ ((-734698294987/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10406997/20000000 : ℚ) : ℝ) ≤ ((-326626952581/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9593003/20000000 : ℚ)) (a := (-734698294987/1000000000000 : ℚ))
      (b := (-326626952581/500000000000 : ℚ)) (t := (9777904820523/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_21 :
    Real.log 2 * nodeT 33 * nodeT 21 ≤
      Real.binEntropy (nodeX 33 * nodeX 21 + nodeF 33 * nodeF 21) := by
  have hp : Real.log ((194767057/400000000 : ℚ) : ℝ) ≤ ((-719660282107/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((205232943/400000000 : ℚ) : ℝ) ≤ ((-333659452879/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (194767057/400000000 : ℚ)) (a := (-719660282107/1000000000000 : ℚ))
      (b := (-333659452879/500000000000 : ℚ)) (t := (24695082498663/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_22 :
    Real.log 2 * nodeT 33 * nodeT 22 ≤
      Real.binEntropy (nodeX 33 * nodeX 22 + nodeF 33 * nodeF 22) := by
  have hp : Real.log ((488371141/1000000000 : ℚ) : ℝ) ≤ ((-716679627349/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((511628859/1000000000 : ℚ) : ℝ) ≤ ((-670155801561/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (488371141/1000000000 : ℚ)) (a := (-716679627349/1000000000000 : ℚ))
      (b := (-670155801561/1000000000000 : ℚ)) (t := (24734632174353/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_23 :
    Real.log 2 * nodeT 33 * nodeT 23 ≤
      Real.binEntropy (nodeX 33 * nodeX 23 + nodeF 33 * nodeF 23) := by
  have hp : Real.log ((245639069/500000000 : ℚ) : ℝ) ≤ ((-88843104883/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((254360931/500000000 : ℚ) : ℝ) ≤ ((-675853851859/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (245639069/500000000 : ℚ)) (a := (-88843104883/125000000000 : ℚ))
      (b := (-675853851859/1000000000000 : ℚ)) (t := (6200964151677/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_24 :
    Real.log 2 * nodeT 33 * nodeT 24 ≤
      Real.binEntropy (nodeX 33 * nodeX 24 + nodeF 33 * nodeF 24) := by
  have hp : Real.log ((98837027/200000000 : ℚ) : ℝ) ≤ ((-88105633099/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101162973/200000000 : ℚ) : ℝ) ≤ ((-85198069511/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98837027/200000000 : ℚ)) (a := (-88105633099/125000000000 : ℚ))
      (b := (-85198069511/125000000000 : ℚ)) (t := (49723077267423/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_25 :
    Real.log 2 * nodeT 33 * nodeT 25 ≤
      Real.binEntropy (nodeX 33 * nodeX 25 + nodeF 33 * nodeF 25) := by
  have hp : Real.log ((124273033/250000000 : ℚ) : ℝ) ≤ ((-139795978761/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((125726967/250000000 : ℚ) : ℝ) ≤ ((-343674145333/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (124273033/250000000 : ℚ)) (a := (-139795978761/200000000000 : ℚ))
      (b := (-343674145333/500000000000 : ℚ)) (t := (24906830762313/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_26 :
    Real.log 2 * nodeT 33 * nodeT 26 ≤
      Real.binEntropy (nodeX 33 * nodeX 26 + nodeF 33 * nodeF 26) := by
  have hp : Real.log ((499999129/1000000000 : ℚ) : ℝ) ≤ ((-346574461279/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((500000871/1000000000 : ℚ) : ℝ) ≤ ((-346572719279/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (499999129/1000000000 : ℚ)) (a := (-346574461279/500000000000 : ℚ))
      (b := (-346572719279/500000000000 : ℚ)) (t := (24942580469163/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_27 :
    Real.log 2 * nodeT 33 * nodeT 27 ≤
      Real.binEntropy (nodeX 33 * nodeX 27 + nodeF 33 * nodeF 27) := by
  have hp : Real.log ((200581051/400000000 : ℚ) : ℝ) ≤ ((-345123068827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((199418949/400000000 : ℚ) : ℝ) ≤ ((-348028332001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (200581051/400000000 : ℚ)) (a := (-345123068827/500000000000 : ℚ))
      (b := (-348028332001/500000000000 : ℚ)) (t := (49914590697/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_28 :
    Real.log 2 * nodeT 33 * nodeT 28 ≤
      Real.binEntropy (nodeX 33 * nodeX 28 + nodeF 33 * nodeF 28) := by
  have hp : Real.log ((251453063/500000000 : ℚ) : ℝ) ≤ ((-687351754527/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((248546937/500000000 : ℚ) : ℝ) ≤ ((-69897638943/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (251453063/500000000 : ℚ)) (a := (-687351754527/1000000000000 : ℚ))
      (b := (-69897638943/100000000000 : ℚ)) (t := (24969000252519/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_29 :
    Real.log 2 * nodeT 33 * nodeT 29 ≤
      Real.binEntropy (nodeX 33 * nodeX 29 + nodeF 33 * nodeF 29) := by
  have hp : Real.log ((505813123/1000000000 : ℚ) : ℝ) ≤ ((-340794000021/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((494186877/1000000000 : ℚ) : ℝ) ≤ ((-704841539803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (505813123/1000000000 : ℚ)) (a := (-340794000021/500000000000 : ℚ))
      (b := (-704841539803/1000000000000 : ℚ)) (t := (4997424020787/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_30 :
    Real.log 2 * nodeT 33 * nodeT 30 ≤
      Real.binEntropy (nodeX 33 * nodeX 30 + nodeF 33 * nodeF 30) := by
  have hp : Real.log ((50535876391353/100000000000000 : ℚ) : ℝ) ≤ ((-85310834793/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49464123608647/100000000000000 : ℚ) : ℝ) ≤ ((-70392255477/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50535876391353/100000000000000 : ℚ)) (a := (-85310834793/125000000000 : ℚ))
      (b := (-70392255477/100000000000 : ℚ)) (t := (24994550043009/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_31 :
    Real.log 2 * nodeT 33 * nodeT 31 ≤
      Real.binEntropy (nodeX 33 * nodeX 31 + nodeF 33 * nodeF 31) := by
  have hp : Real.log ((50416790783613/100000000000000 : ℚ) : ℝ) ≤ ((-684845915921/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49583209216387/100000000000000 : ℚ) : ℝ) ≤ ((-701517933429/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50416790783613/100000000000000 : ℚ)) (a := (-684845915921/1000000000000 : ℚ))
      (b := (-701517933429/1000000000000 : ℚ)) (t := (390591797121/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_32 :
    Real.log 2 * nodeT 33 * nodeT 32 ≤
      Real.binEntropy (nodeX 33 * nodeX 32 + nodeF 33 * nodeF 32) := by
  have hp : Real.log ((12574427129719/25000000000000 : ℚ) : ℝ) ≤ ((-687210666201/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12425572870281/25000000000000 : ℚ) : ℝ) ≤ ((-139823829537/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12574427129719/25000000000000 : ℚ)) (a := (-687210666201/1000000000000 : ℚ))
      (b := (-139823829537/200000000000 : ℚ)) (t := (249992950041/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_33_33 :
    Real.log 2 * nodeT 33 * nodeT 33 ≤
      Real.binEntropy (nodeX 33 * nodeX 33 + nodeF 33 * nodeF 33) := by
  have hp : Real.log ((50238169058009/100000000000000 : ℚ) : ℝ) ≤ ((-344197554199/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49761830941991/100000000000000 : ℚ) : ℝ) ≤ ((-697921942773/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50238169058009/100000000000000 : ℚ)) (a := (-344197554199/500000000000 : ℚ))
      (b := (-697921942773/1000000000000 : ℚ)) (t := (24999590001681/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_33 (j : ℕ) (hj : j ≤ 33) :
    Real.log 2 * nodeT 33 * nodeT j ≤
      Real.binEntropy (nodeX 33 * nodeX j + nodeF 33 * nodeF j) := by
  interval_cases j
  · exact pair_33_00
  · exact pair_33_01
  · exact pair_33_02
  · exact pair_33_03
  · exact pair_33_04
  · exact pair_33_05
  · exact pair_33_06
  · exact pair_33_07
  · exact pair_33_08
  · exact pair_33_09
  · exact pair_33_10
  · exact pair_33_11
  · exact pair_33_12
  · exact pair_33_13
  · exact pair_33_14
  · exact pair_33_15
  · exact pair_33_16
  · exact pair_33_17
  · exact pair_33_18
  · exact pair_33_19
  · exact pair_33_20
  · exact pair_33_21
  · exact pair_33_22
  · exact pair_33_23
  · exact pair_33_24
  · exact pair_33_25
  · exact pair_33_26
  · exact pair_33_27
  · exact pair_33_28
  · exact pair_33_29
  · exact pair_33_30
  · exact pair_33_31
  · exact pair_33_32
  · exact pair_33_33

end Frankl.Certificate
