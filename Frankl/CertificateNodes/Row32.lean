import Frankl.CertificateNodes.Row30

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_32_00 :
    Real.log 2 * nodeT 32 * nodeT 0 ≤
      Real.binEntropy (nodeX 32 * nodeX 0 + nodeF 32 * nodeF 0) := by
  have h : 0 ≤ nodeX 32 * nodeX 0 + nodeF 32 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 32 * nodeX 0 + nodeF 32 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_32_01 :
    Real.log 2 * nodeT 32 * nodeT 1 ≤
      Real.binEntropy (nodeX 32 * nodeX 1 + nodeF 32 * nodeF 1) := by
  have hp : Real.log ((2413573/100000000 : ℚ) : ℝ) ≤ ((-1862030981897/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97586427/100000000 : ℚ) : ℝ) ≤ ((-24431769859/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/100000000 : ℚ)) (a := (-1862030981897/500000000000 : ℚ))
      (b := (-24431769859/1000000000000 : ℚ)) (t := (1471420571/12500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_02 :
    Real.log 2 * nodeT 32 * nodeT 2 ≤
      Real.binEntropy (nodeX 32 * nodeX 2 + nodeF 32 * nodeF 2) := by
  have hp : Real.log ((2413573/50000000 : ℚ) : ℝ) ≤ ((-1515457391617/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47586427/50000000 : ℚ) : ℝ) ≤ ((-12368857977/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/50000000 : ℚ)) (a := (-1515457391617/500000000000 : ℚ))
      (b := (-12368857977/250000000000 : ℚ)) (t := (832433351/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_03 :
    Real.log 2 * nodeT 32 * nodeT 3 ≤
      Real.binEntropy (nodeX 32 * nodeX 3 + nodeF 32 * nodeF 3) := by
  have hp : Real.log ((7240719/100000000 : ℚ) : ℝ) ≤ ((-1312724837563/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((92759281/100000000 : ℚ) : ℝ) ≤ ((-75162424813/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7240719/100000000 : ℚ)) (a := (-1312724837563/500000000000 : ℚ))
      (b := (-75162424813/1000000000000 : ℚ)) (t := (14913651721/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_04 :
    Real.log 2 * nodeT 32 * nodeT 4 ≤
      Real.binEntropy (nodeX 32 * nodeX 4 + nodeF 32 * nodeF 4) := by
  have hp : Real.log ((2413573/25000000 : ℚ) : ℝ) ≤ ((-1168883801337/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22586427/25000000 : ℚ) : ℝ) ≤ ((-4061066969/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/25000000 : ℚ)) (a := (-1168883801337/500000000000 : ℚ))
      (b := (-4061066969/40000000000 : ℚ)) (t := (94019569571/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_05 :
    Real.log 2 * nodeT 32 * nodeT 5 ≤
      Real.binEntropy (nodeX 32 * nodeX 5 + nodeF 32 * nodeF 5) := by
  have hp : Real.log ((2413573/20000000 : ℚ) : ℝ) ≤ ((-13216400321/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17586427/20000000 : ℚ) : ℝ) ≤ ((-128604862211/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/20000000 : ℚ)) (a := (-13216400321/6250000000 : ℚ))
      (b := (-128604862211/1000000000000 : ℚ)) (t := (13996870057/31250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_06 :
    Real.log 2 * nodeT 32 * nodeT 6 ≤
      Real.binEntropy (nodeX 32 * nodeX 6 + nodeF 32 * nodeF 6) := by
  have hp : Real.log ((7240719/50000000 : ℚ) : ℝ) ≤ ((-966151247283/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((42759281/50000000 : ℚ) : ℝ) ≤ ((-156436734189/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7240719/50000000 : ℚ)) (a := (-966151247283/500000000000 : ℚ))
      (b := (-156436734189/1000000000000 : ℚ)) (t := (64317863617/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_07 :
    Real.log 2 * nodeT 32 * nodeT 7 ≤
      Real.binEntropy (nodeX 32 * nodeX 7 + nodeF 32 * nodeF 7) := by
  have hp : Real.log ((16895011/100000000 : ℚ) : ℝ) ≤ ((-889075907369/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83104989/100000000 : ℚ) : ℝ) ≤ ((-5783295307/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16895011/100000000 : ℚ)) (a := (-889075907369/500000000000 : ℚ))
      (b := (-5783295307/31250000000 : ℚ)) (t := (144129667349/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_08 :
    Real.log 2 * nodeT 32 * nodeT 8 ≤
      Real.binEntropy (nodeX 32 * nodeX 8 + nodeF 32 * nodeF 8) := by
  have hp : Real.log ((2413573/12500000 : ℚ) : ℝ) ≤ ((-822310211057/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10086427/12500000 : ℚ) : ℝ) ≤ ((-42907597127/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/12500000 : ℚ)) (a := (-822310211057/500000000000 : ℚ))
      (b := (-42907597127/200000000000 : ℚ)) (t := (157943191073/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_09 :
    Real.log 2 * nodeT 32 * nodeT 9 ≤
      Real.binEntropy (nodeX 32 * nodeX 9 + nodeF 32 * nodeF 9) := by
  have hp : Real.log ((21722157/100000000 : ℚ) : ℝ) ≤ ((-1526837386457/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((78277843/100000000 : ℚ) : ℝ) ≤ ((-244905598767/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21722157/100000000 : ℚ)) (a := (-1526837386457/1000000000000 : ℚ))
      (b := (-244905598767/1000000000000 : ℚ)) (t := (338932271219/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_10 :
    Real.log 2 * nodeT 32 * nodeT 10 ≤
      Real.binEntropy (nodeX 32 * nodeX 10 + nodeF 32 * nodeF 10) := by
  have hp : Real.log ((2413573/10000000 : ℚ) : ℝ) ≤ ((-3553692177/2500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7586427/10000000 : ℚ) : ℝ) ≤ ((-276224363409/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/10000000 : ℚ)) (a := (-3553692177/2500000000 : ℚ))
      (b := (-276224363409/1000000000000 : ℚ)) (t := (180032249283/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_11 :
    Real.log 2 * nodeT 32 * nodeT 11 ≤
      Real.binEntropy (nodeX 32 * nodeX 11 + nodeF 32 * nodeF 11) := by
  have hp : Real.log ((26549303/100000000 : ℚ) : ℝ) ≤ ((-265233338199/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73450697/100000000 : ℚ) : ℝ) ≤ ((-308555793961/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26549303/100000000 : ℚ)) (a := (-265233338199/200000000000 : ℚ))
      (b := (-308555793961/1000000000000 : ℚ)) (t := (379433561177/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_12 :
    Real.log 2 * nodeT 32 * nodeT 12 ≤
      Real.binEntropy (nodeX 32 * nodeX 12 + nodeF 32 * nodeF 12) := by
  have hp : Real.log ((7240719/25000000 : ℚ) : ℝ) ≤ ((-619577657003/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17759281/25000000 : ℚ) : ℝ) ≤ ((-170983786177/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7240719/25000000 : ℚ)) (a := (-619577657003/500000000000 : ℚ))
      (b := (-170983786177/500000000000 : ℚ)) (t := (397160706627/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_13 :
    Real.log 2 * nodeT 32 * nodeT 13 ≤
      Real.binEntropy (nodeX 32 * nodeX 13 + nodeF 32 * nodeF 13) := by
  have hp : Real.log ((31376449/100000000 : ℚ) : ℝ) ≤ ((-289778151583/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((68623551/100000000 : ℚ) : ℝ) ≤ ((-94133600283/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (31376449/100000000 : ℚ)) (a := (-289778151583/250000000000 : ℚ))
      (b := (-94133600283/250000000000 : ℚ)) (t := (206672516467/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_14 :
    Real.log 2 * nodeT 32 * nodeT 14 ≤
      Real.binEntropy (nodeX 32 * nodeX 14 + nodeF 32 * nodeF 14) := by
  have hp : Real.log ((16895011/50000000 : ℚ) : ℝ) ≤ ((-542502317089/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33104989/50000000 : ℚ) : ℝ) ≤ ((-103084752331/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16895011/50000000 : ℚ)) (a := (-542502317089/500000000000 : ℚ))
      (b := (-103084752331/250000000000 : ℚ)) (t := (214034269229/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_15 :
    Real.log 2 * nodeT 32 * nodeT 15 ≤
      Real.binEntropy (nodeX 32 * nodeX 15 + nodeF 32 * nodeF 15) := by
  have hp : Real.log ((7240719/20000000 : ℚ) : ℝ) ≤ ((-1016011762691/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12759281/20000000 : ℚ) : ℝ) ≤ ((-14046042037/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7240719/20000000 : ℚ)) (a := (-1016011762691/1000000000000 : ℚ))
      (b := (-14046042037/31250000000 : ℚ)) (t := (441399621831/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_16 :
    Real.log 2 * nodeT 32 * nodeT 16 ≤
      Real.binEntropy (nodeX 32 * nodeX 16 + nodeF 32 * nodeF 16) := by
  have hp : Real.log ((2413573/6250000 : ℚ) : ℝ) ≤ ((-475736620777/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3836427/6250000 : ℚ) : ℝ) ≤ ((-9760799981/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/6250000 : ℚ)) (a := (-475736620777/500000000000 : ℚ))
      (b := (-9760799981/20000000000 : ℚ)) (t := (90679136381/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_17 :
    Real.log 2 * nodeT 32 * nodeT 17 ≤
      Real.binEntropy (nodeX 32 * nodeX 17 + nodeF 32 * nodeF 17) := by
  have hp : Real.log ((41030741/100000000 : ℚ) : ℝ) ≤ ((-890848619737/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((58969259/100000000 : ℚ) : ℝ) ≤ ((-528153911763/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (41030741/100000000 : ℚ)) (a := (-890848619737/1000000000000 : ℚ))
      (b := (-528153911763/1000000000000 : ℚ)) (t := (464105167711/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_18 :
    Real.log 2 * nodeT 32 * nodeT 18 ≤
      Real.binEntropy (nodeX 32 * nodeX 18 + nodeF 32 * nodeF 18) := by
  have hp : Real.log ((21722157/50000000 : ℚ) : ℝ) ≤ ((-833690205897/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((28277843/50000000 : ℚ) : ℝ) ≤ ((-56994444029/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21722157/50000000 : ℚ)) (a := (-833690205897/1000000000000 : ℚ))
      (b := (-56994444029/100000000000 : ℚ)) (t := (118392182109/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_19 :
    Real.log 2 * nodeT 32 * nodeT 19 ≤
      Real.binEntropy (nodeX 32 * nodeX 19 + nodeF 32 * nodeF 19) := by
  have hp : Real.log ((45857887/100000000 : ℚ) : ℝ) ≤ ((-779622984627/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((54142113/100000000 : ℚ) : ℝ) ≤ ((-122711574823/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (45857887/100000000 : ℚ)) (a := (-779622984627/1000000000000 : ℚ))
      (b := (-122711574823/200000000000 : ℚ)) (t := (96364122679/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_20 :
    Real.log 2 * nodeT 32 * nodeT 20 ≤
      Real.binEntropy (nodeX 32 * nodeX 20 + nodeF 32 * nodeF 20) := by
  have hp : Real.log ((2413573/5000000 : ℚ) : ℝ) ≤ ((-1138015141/1562500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2586427/5000000 : ℚ) : ℝ) ≤ ((-131832105167/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2413573/5000000 : ℚ)) (a := (-1138015141/1562500000 : ℚ))
      (b := (-131832105167/200000000000 : ℚ)) (t := (97777894403/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_21 :
    Real.log 2 * nodeT 32 * nodeT 21 ≤
      Real.binEntropy (nodeX 32 * nodeX 21 + nodeF 32 * nodeF 21) := by
  have hp : Real.log ((48957887/100000000 : ℚ) : ℝ) ≤ ((-89276213299/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51042113/100000000 : ℚ) : ℝ) ≤ ((-336259574451/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48957887/100000000 : ℚ)) (a := (-89276213299/125000000000 : ℚ))
      (b := (-336259574451/500000000000 : ℚ)) (t := (246947910943/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_22 :
    Real.log 2 * nodeT 32 * nodeT 22 ≤
      Real.binEntropy (nodeX 32 * nodeX 22 + nodeF 32 * nodeF 22) := by
  have hp : Real.log ((122737931/250000000 : ℚ) : ℝ) ≤ ((-71140947781/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((127262069/250000000 : ℚ) : ℝ) ≤ ((-168803105533/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (122737931/250000000 : ℚ)) (a := (-71140947781/100000000000 : ℚ))
      (b := (-168803105533/250000000000 : ℚ)) (t := (247343403033/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_23 :
    Real.log 2 * nodeT 32 * nodeT 23 ≤
      Real.binEntropy (nodeX 32 * nodeX 23 + nodeF 32 * nodeF 23) := by
  have hp : Real.log ((61712179/125000000 : ℚ) : ℝ) ≤ ((-705832435267/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63287821/125000000 : ℚ) : ℝ) ≤ ((-170155206981/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61712179/125000000 : ℚ)) (a := (-705832435267/1000000000000 : ℚ))
      (b := (-170155206981/250000000000 : ℚ)) (t := (62008909797/62500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_24 :
    Real.log 2 * nodeT 32 * nodeT 24 ≤
      Real.binEntropy (nodeX 32 * nodeX 24 + nodeF 32 * nodeF 24) := by
  have hp : Real.log ((24822157/50000000 : ℚ) : ℝ) ≤ ((-700286323703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25177843/50000000 : ℚ) : ℝ) ≤ ((-686058643703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24822157/50000000 : ℚ)) (a := (-700286323703/1000000000000 : ℚ))
      (b := (-686058643703/1000000000000 : ℚ)) (t := (497224905303/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_25 :
    Real.log 2 * nodeT 32 * nodeT 25 ≤
      Real.binEntropy (nodeX 32 * nodeX 25 + nodeF 32 * nodeF 25) := by
  have hp : Real.log ((31199303/62500000 : ℚ) : ℝ) ≤ ((-694770801917/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31300697/62500000 : ℚ) : ℝ) ≤ ((-69152619107/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (31199303/62500000 : ℚ)) (a := (-694770801917/1000000000000 : ℚ))
      (b := (-69152619107/100000000000 : ℚ)) (t := (249065368593/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_26 :
    Real.log 2 * nodeT 32 * nodeT 26 ≤
      Real.binEntropy (nodeX 32 * nodeX 26 + nodeF 32 * nodeF 26) := by
  have hp : Real.log ((125483639/250000000 : ℚ) : ℝ) ≤ ((-689285534319/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((124516361/250000000 : ℚ) : ℝ) ≤ ((-697023796933/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (125483639/250000000 : ℚ)) (a := (-689285534319/1000000000000 : ℚ))
      (b := (-697023796933/1000000000000 : ℚ)) (t := (249422861443/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_27 :
    Real.log 2 * nodeT 32 * nodeT 27 ≤
      Real.binEntropy (nodeX 32 * nodeX 27 + nodeF 32 * nodeF 27) := by
  have hp : Real.log ((50330741/100000000 : ℚ) : ℝ) ≤ ((-27462165699/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49669259/100000000 : ℚ) : ℝ) ≤ ((-349891987719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50330741/100000000 : ℚ)) (a := (-27462165699/40000000000 : ℚ))
      (b := (-349891987719/500000000000 : ℚ)) (t := (499140017/500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_28 :
    Real.log 2 * nodeT 32 * nodeT 28 ≤
      Real.binEntropy (nodeX 32 * nodeX 28 + nodeF 32 * nodeF 28) := by
  have hp : Real.log ((63085033/125000000 : ℚ) : ℝ) ≤ ((-136766038163/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61914967/125000000 : ℚ) : ℝ) ≤ ((-702551793621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63085033/125000000 : ℚ)) (a := (-136766038163/200000000000 : ℚ))
      (b := (-702551793621/1000000000000 : ℚ)) (t := (249687056159/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_29 :
    Real.log 2 * nodeT 32 * nodeT 29 ≤
      Real.binEntropy (nodeX 32 * nodeX 29 + nodeF 32 * nodeF 29) := by
  have hp : Real.log ((126856493/250000000 : ℚ) : ℝ) ≤ ((-678404446683/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123143507/250000000 : ℚ) : ℝ) ≤ ((-354055259501/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (126856493/250000000 : ℚ)) (a := (-678404446683/1000000000000 : ℚ))
      (b := (-354055259501/500000000000 : ℚ)) (t := (49973650507/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_30 :
    Real.log 2 * nodeT 32 * nodeT 30 ≤
      Real.binEntropy (nodeX 32 * nodeX 30 + nodeF 32 * nodeF 30) := by
  have hp : Real.log ((12667460598423/25000000000000 : ℚ) : ℝ) ≤ ((-169959819237/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12332539401577/25000000000000 : ℚ) : ℝ) ≤ ((-353317287903/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12667460598423/25000000000000 : ℚ)) (a := (-169959819237/250000000000 : ℚ))
      (b := (-353317287903/500000000000 : ℚ)) (t := (249942551049/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_31 :
    Real.log 2 * nodeT 32 * nodeT 31 ≤
      Real.binEntropy (nodeX 32 * nodeX 31 + nodeF 32 * nodeF 31) := by
  have hp : Real.log ((12630246520083/25000000000000 : ℚ) : ℝ) ≤ ((-4267383563/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12369753479917/25000000000000 : ℚ) : ℝ) ≤ ((-351810783763/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12630246520083/25000000000000 : ℚ)) (a := (-4267383563/6250000000 : ℚ))
      (b := (-351810783763/500000000000 : ℚ)) (t := (3905871881/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_32_32 :
    Real.log 2 * nodeT 32 * nodeT 32 ≤
      Real.binEntropy (nodeX 32 * nodeX 32 + nodeF 32 * nodeF 32) := by
  have hp : Real.log ((3148258326329/6250000000000 : ℚ) : ℝ) ≤ ((-10714563689/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3101741673671/6250000000000 : ℚ) : ℝ) ≤ ((-140123535961/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3148258326329/6250000000000 : ℚ)) (a := (-10714563689/15625000000 : ℚ))
      (b := (-140123535961/200000000000 : ℚ)) (t := (2499900001/2500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_32 (j : ℕ) (hj : j ≤ 32) :
    Real.log 2 * nodeT 32 * nodeT j ≤
      Real.binEntropy (nodeX 32 * nodeX j + nodeF 32 * nodeF j) := by
  interval_cases j
  · exact pair_32_00
  · exact pair_32_01
  · exact pair_32_02
  · exact pair_32_03
  · exact pair_32_04
  · exact pair_32_05
  · exact pair_32_06
  · exact pair_32_07
  · exact pair_32_08
  · exact pair_32_09
  · exact pair_32_10
  · exact pair_32_11
  · exact pair_32_12
  · exact pair_32_13
  · exact pair_32_14
  · exact pair_32_15
  · exact pair_32_16
  · exact pair_32_17
  · exact pair_32_18
  · exact pair_32_19
  · exact pair_32_20
  · exact pair_32_21
  · exact pair_32_22
  · exact pair_32_23
  · exact pair_32_24
  · exact pair_32_25
  · exact pair_32_26
  · exact pair_32_27
  · exact pair_32_28
  · exact pair_32_29
  · exact pair_32_30
  · exact pair_32_31
  · exact pair_32_32

end Frankl.Certificate
