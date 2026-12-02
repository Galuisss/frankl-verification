import Frankl.CertificateNodes.Row41

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_43_00 :
    Real.log 2 * nodeT 43 * nodeT 0 ≤
      Real.binEntropy (nodeX 43 * nodeX 0 + nodeF 43 * nodeF 0) := by
  have h : 0 ≤ nodeX 43 * nodeX 0 + nodeF 43 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 43 * nodeX 0 + nodeF 43 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_43_01 :
    Real.log 2 * nodeT 43 * nodeT 1 ≤
      Real.binEntropy (nodeX 43 * nodeX 1 + nodeF 43 * nodeF 1) := by
  have hp : Real.log ((8551079/400000000 : ℚ) : ℝ) ≤ ((-480675884161/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391448921/400000000 : ℚ) : ℝ) ≤ ((-21609510173/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/400000000 : ℚ)) (a := (-480675884161/125000000000 : ℚ))
      (b := (-21609510173/1000000000000 : ℚ)) (t := (147010538899/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_02 :
    Real.log 2 * nodeT 43 * nodeT 2 ≤
      Real.binEntropy (nodeX 43 * nodeX 2 + nodeF 43 * nodeF 2) := by
  have hp : Real.log ((8551079/200000000 : ℚ) : ℝ) ≤ ((-394032486591/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191448921/200000000 : ℚ) : ℝ) ≤ ((-43696324573/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/200000000 : ℚ)) (a := (-394032486591/125000000000 : ℚ))
      (b := (-43696324573/1000000000000 : ℚ)) (t := (83168930719/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_03 :
    Real.log 2 * nodeT 43 * nodeT 3 ≤
      Real.binEntropy (nodeX 43 * nodeX 3 + nodeF 43 * nodeF 3) := by
  have hp : Real.log ((25653237/400000000 : ℚ) : ℝ) ≤ ((-137339739231/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((374346763/400000000 : ℚ) : ℝ) ≤ ((-66282005453/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25653237/400000000 : ℚ)) (a := (-137339739231/50000000000 : ℚ))
      (b := (-66282005453/1000000000000 : ℚ)) (t := (1490032163249/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_04 :
    Real.log 2 * nodeT 43 * nodeT 4 ≤
      Real.binEntropy (nodeX 43 * nodeX 4 + nodeF 43 * nodeF 4) := by
  have hp : Real.log ((8551079/100000000 : ℚ) : ℝ) ≤ ((-307389089021/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91448921/100000000 : ℚ) : ℝ) ≤ ((-44694805007/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/100000000 : ℚ)) (a := (-307389089021/125000000000 : ℚ))
      (b := (-44694805007/500000000000 : ℚ)) (t := (9393553319899/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_05 :
    Real.log 2 * nodeT 43 * nodeT 5 ≤
      Real.binEntropy (nodeX 43 * nodeX 5 + nodeF 43 * nodeF 5) := by
  have hp : Real.log ((8551079/80000000 : ℚ) : ℝ) ≤ ((-1117984580427/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71448921/80000000 : ℚ) : ℝ) ≤ ((-56521915939/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/80000000 : ℚ)) (a := (-1117984580427/500000000000 : ℚ))
      (b := (-56521915939/500000000000 : ℚ)) (t := (1398435940433/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_06 :
    Real.log 2 * nodeT 43 * nodeT 6 ≤
      Real.binEntropy (nodeX 43 * nodeX 6 + nodeF 43 * nodeF 6) := by
  have hp : Real.log ((25653237/200000000 : ℚ) : ℝ) ≤ ((-102682380203/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((174346763/200000000 : ℚ) : ℝ) ≤ ((-68635579849/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25653237/200000000 : ℚ)) (a := (-102682380203/50000000000 : ℚ))
      (b := (-68635579849/500000000000 : ℚ)) (t := (6426037516073/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_07 :
    Real.log 2 * nodeT 43 * nodeT 7 ≤
      Real.binEntropy (nodeX 43 * nodeX 7 + nodeF 43 * nodeF 7) := by
  have hp : Real.log ((59857553/400000000 : ℚ) : ℝ) ≤ ((-237437115529/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((340142447/400000000 : ℚ) : ℝ) ≤ ((-16210005547/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (59857553/400000000 : ℚ)) (a := (-237437115529/125000000000 : ℚ))
      (b := (-16210005547/100000000000 : ℚ)) (t := (14400084167581/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_08 :
    Real.log 2 * nodeT 43 * nodeT 8 ≤
      Real.binEntropy (nodeX 43 * nodeX 8 + nodeF 43 * nodeF 8) := by
  have hp : Real.log ((8551079/50000000 : ℚ) : ℝ) ≤ ((-220745691451/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41448921/50000000 : ℚ) : ℝ) ≤ ((-37512231109/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/50000000 : ℚ)) (a := (-220745691451/125000000000 : ℚ))
      (b := (-37512231109/200000000000 : ℚ)) (t := (15780201862537/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_09 :
    Real.log 2 * nodeT 43 * nodeT 9 ≤
      Real.binEntropy (nodeX 43 * nodeX 9 + nodeF 43 * nodeF 9) := by
  have hp : Real.log ((76959711/400000000 : ℚ) : ℝ) ≤ ((-103011405997/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((323040289/400000000 : ℚ) : ℝ) ≤ ((-106843748957/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76959711/400000000 : ℚ)) (a := (-103011405997/62500000000 : ℚ))
      (b := (-106843748957/500000000000 : ℚ)) (t := (33862932749611/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_10 :
    Real.log 2 * nodeT 43 * nodeT 10 ≤
      Real.binEntropy (nodeX 43 * nodeX 10 + nodeF 43 * nodeF 10) := by
  have hp : Real.log ((8551079/40000000 : ℚ) : ℝ) ≤ ((-771410990147/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31448921/40000000 : ℚ) : ℝ) ≤ ((-240514779979/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/40000000 : ℚ)) (a := (-771410990147/500000000000 : ℚ))
      (b := (-240514779979/1000000000000 : ℚ)) (t := (17987133324027/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_11 :
    Real.log 2 * nodeT 43 * nodeT 11 ≤
      Real.binEntropy (nodeX 43 * nodeX 11 + nodeF 43 * nodeF 11) := by
  have hp : Real.log ((94061869/400000000 : ℚ) : ℝ) ≤ ((-1447511800489/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((305938131/400000000 : ℚ) : ℝ) ≤ ((-268081651869/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (94061869/400000000 : ℚ)) (a := (-1447511800489/1000000000000 : ℚ))
      (b := (-268081651869/1000000000000 : ℚ)) (t := (37909441667713/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_12 :
    Real.log 2 * nodeT 43 * nodeT 12 ≤
      Real.binEntropy (nodeX 43 * nodeX 12 + nodeF 43 * nodeF 12) := by
  have hp : Real.log ((25653237/100000000 : ℚ) : ℝ) ≤ ((-2721000847/2000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((74346763/100000000 : ℚ) : ℝ) ≤ ((-5928601027/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25653237/100000000 : ℚ)) (a := (-2721000847/2000000000 : ℚ))
      (b := (-5928601027/20000000000 : ℚ)) (t := (39680571728763/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_13 :
    Real.log 2 * nodeT 43 * nodeT 13 ≤
      Real.binEntropy (nodeX 43 * nodeX 13 + nodeF 43 * nodeF 13) := by
  have hp : Real.log ((111164027/400000000 : ℚ) : ℝ) ≤ ((-640228857913/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((288835973/400000000 : ℚ) : ℝ) ≤ ((-325605587593/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111164027/400000000 : ℚ)) (a := (-640228857913/500000000000 : ℚ))
      (b := (-325605587593/1000000000000 : ℚ)) (t := (20648778887723/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_14 :
    Real.log 2 * nodeT 43 * nodeT 14 ≤
      Real.binEntropy (nodeX 43 * nodeX 14 + nodeF 43 * nodeF 14) := by
  have hp : Real.log ((59857553/200000000 : ℚ) : ℝ) ≤ ((-1206349743673/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((140142447/200000000 : ℚ) : ℝ) ≤ ((-88914495661/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (59857553/200000000 : ℚ)) (a := (-1206349743673/1000000000000 : ℚ))
      (b := (-88914495661/250000000000 : ℚ)) (t := (21384296157301/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_15 :
    Real.log 2 * nodeT 43 * nodeT 15 ≤
      Real.binEntropy (nodeX 43 * nodeX 15 + nodeF 43 * nodeF 15) := by
  have hp : Real.log ((25653237/80000000 : ℚ) : ℝ) ≤ ((-568678436093/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((54346763/80000000 : ℚ) : ℝ) ≤ ((-193320790647/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25653237/80000000 : ℚ)) (a := (-568678436093/500000000000 : ℚ))
      (b := (-193320790647/500000000000 : ℚ)) (t := (44100509095839/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_16 :
    Real.log 2 * nodeT 43 * nodeT 16 ≤
      Real.binEntropy (nodeX 43 * nodeX 16 + nodeF 43 * nodeF 16) := by
  have hp : Real.log ((8551079/25000000 : ℚ) : ℝ) ≤ ((-134102293881/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16448921/25000000 : ℚ) : ℝ) ≤ ((-41861594251/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/25000000 : ℚ)) (a := (-134102293881/125000000000 : ℚ))
      (b := (-41861594251/100000000000 : ℚ)) (t := (9059808574789/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_17 :
    Real.log 2 * nodeT 43 * nodeT 17 ≤
      Real.binEntropy (nodeX 43 * nodeX 17 + nodeF 43 * nodeF 17) := by
  have hp : Real.log ((145368343/400000000 : ℚ) : ℝ) ≤ ((-63262108077/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((254631657/400000000 : ℚ) : ℝ) ≤ ((-451646528569/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (145368343/400000000 : ℚ)) (a := (-63262108077/62500000000 : ℚ))
      (b := (-451646528569/1000000000000 : ℚ)) (t := (46369034221559/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_18 :
    Real.log 2 * nodeT 43 * nodeT 18 ≤
      Real.binEntropy (nodeX 43 * nodeX 18 + nodeF 43 * nodeF 18) := by
  have hp : Real.log ((76959711/200000000 : ℚ) : ℝ) ≤ ((-14922426803/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123040289/200000000 : ℚ) : ℝ) ≤ ((-12145137799/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76959711/200000000 : ℚ)) (a := (-14922426803/15625000000 : ℚ))
      (b := (-12145137799/25000000000 : ℚ)) (t := (11828636106021/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_19 :
    Real.log 2 * nodeT 43 * nodeT 19 ≤
      Real.binEntropy (nodeX 43 * nodeX 19 + nodeF 43 * nodeF 19) := by
  have hp : Real.log ((162470501/400000000 : ℚ) : ℝ) ≤ ((-900968094121/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((237529499/400000000 : ℚ) : ℝ) ≤ ((-521172725027/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (162470501/400000000 : ℚ)) (a := (-900968094121/1000000000000 : ℚ))
      (b := (-521172725027/1000000000000 : ℚ)) (t := (9627799070351/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_20 :
    Real.log 2 * nodeT 43 * nodeT 20 ≤
      Real.binEntropy (nodeX 43 * nodeX 20 + nodeF 43 * nodeF 20) := by
  have hp : Real.log ((8551079/20000000 : ℚ) : ℝ) ≤ ((-424837399867/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11448921/20000000 : ℚ) : ℝ) ≤ ((-557836783799/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8551079/20000000 : ℚ)) (a := (-424837399867/500000000000 : ℚ))
      (b := (-557836783799/1000000000000 : ℚ)) (t := (9769049877307/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_21 :
    Real.log 2 * nodeT 43 * nodeT 21 ≤
      Real.binEntropy (nodeX 43 * nodeX 21 + nodeF 43 * nodeF 21) := by
  have hp : Real.log ((176670501/400000000 : ℚ) : ℝ) ≤ ((-102147265711/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((223329499/400000000 : ℚ) : ℝ) ≤ ((-18213009131/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (176670501/400000000 : ℚ)) (a := (-102147265711/125000000000 : ℚ))
      (b := (-18213009131/31250000000 : ℚ)) (t := (24672718448567/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_22 :
    Real.log 2 * nodeT 43 * nodeT 22 ≤
      Real.binEntropy (nodeX 43 * nodeX 22 + nodeF 43 * nodeF 22) := by
  have hp : Real.log ((444500713/1000000000 : ℚ) : ℝ) ≤ ((-101350452497/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((555499287/1000000000 : ℚ) : ℝ) ≤ ((-146971988357/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (444500713/1000000000 : ℚ)) (a := (-101350452497/125000000000 : ℚ))
      (b := (-146971988357/250000000000 : ℚ)) (t := (24712232307777/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_23 :
    Real.log 2 * nodeT 43 * nodeT 23 ≤
      Real.binEntropy (nodeX 43 * nodeX 23 + nodeF 43 * nodeF 23) := by
  have hp : Real.log ((225074817/500000000 : ℚ) : ℝ) ≤ ((-798175231487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((274925183/500000000 : ℚ) : ℝ) ≤ ((-299054549793/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (225074817/500000000 : ℚ)) (a := (-798175231487/1000000000000 : ℚ))
      (b := (-299054549793/500000000000 : ℚ)) (t := (6195348512493/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_24 :
    Real.log 2 * nodeT 43 * nodeT 24 ≤
      Real.binEntropy (nodeX 43 * nodeX 24 + nodeF 43 * nodeF 24) := by
  have hp : Real.log ((91159711/200000000 : ℚ) : ℝ) ≤ ((-392852166211/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((108840289/200000000 : ℚ) : ℝ) ≤ ((-608435797359/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91159711/200000000 : ℚ)) (a := (-392852166211/500000000000 : ℚ))
      (b := (-608435797359/1000000000000 : ℚ)) (t := (49678047679407/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_25 :
    Real.log 2 * nodeT 43 * nodeT 25 ≤
      Real.binEntropy (nodeX 43 * nodeX 25 + nodeF 43 * nodeF 25) := by
  have hp : Real.log ((115361869/250000000 : ℚ) : ℝ) ≤ ((-773387042997/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((134638131/250000000 : ℚ) : ℝ) ≤ ((-309435124767/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (115361869/250000000 : ℚ)) (a := (-773387042997/1000000000000 : ℚ))
      (b := (-309435124767/500000000000 : ℚ)) (t := (24884274951417/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_26 :
    Real.log 2 * nodeT 43 * nodeT 26 ≤
      Real.binEntropy (nodeX 43 * nodeX 26 + nodeF 43 * nodeF 26) := by
  have hp : Real.log ((467096397/1000000000 : ℚ) : ℝ) ≤ ((-190304906263/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((532903603/1000000000 : ℚ) : ℝ) ≤ ((-31470736429/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (467096397/1000000000 : ℚ)) (a := (-190304906263/250000000000 : ℚ))
      (b := (-31470736429/50000000000 : ℚ)) (t := (24919992283067/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_27 :
    Real.log 2 * nodeT 43 * nodeT 27 ≤
      Real.binEntropy (nodeX 43 * nodeX 27 + nodeF 43 * nodeF 27) := by
  have hp : Real.log ((187968343/400000000 : ℚ) : ℝ) ≤ ((-755190986751/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((212031657/400000000 : ℚ) : ℝ) ≤ ((-634728958109/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (187968343/400000000 : ℚ)) (a := (-755190986751/1000000000000 : ℚ))
      (b := (-634728958109/1000000000000 : ℚ)) (t := (49869387673/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_28 :
    Real.log 2 * nodeT 43 * nodeT 28 ≤
      Real.binEntropy (nodeX 43 * nodeX 28 + nodeF 43 * nodeF 28) := by
  have hp : Real.log ((236372659/500000000 : ℚ) : ℝ) ≤ ((-187299618811/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((263627341/500000000 : ℚ) : ℝ) ≤ ((-640071579621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (236372659/500000000 : ℚ)) (a := (-187299618811/250000000000 : ℚ))
      (b := (-640071579621/1000000000000 : ℚ)) (t := (24946388140471/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_29 :
    Real.log 2 * nodeT 43 * nodeT 29 ≤
      Real.binEntropy (nodeX 43 * nodeX 29 + nodeF 43 * nodeF 29) := by
  have hp : Real.log ((478394239/1000000000 : ℚ) : ℝ) ≤ ((-737320118639/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((521605761/1000000000 : ℚ) : ℝ) ≤ ((-130168644713/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (478394239/1000000000 : ℚ)) (a := (-737320118639/1000000000000 : ℚ))
      (b := (-130168644713/200000000000 : ℚ)) (t := (4992898316483/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_30 :
    Real.log 2 * nodeT 43 * nodeT 30 ≤
      Real.binEntropy (nodeX 43 * nodeX 30 + nodeF 43 * nodeF 30) := by
  have hp : Real.log ((48258411457629/100000000000000 : ℚ) : ℝ) ≤ ((-145720008533/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51741588542371/100000000000000 : ℚ) : ℝ) ≤ ((-329454153647/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48258411457629/100000000000000 : ℚ)) (a := (-145720008533/200000000000 : ℚ))
      (b := (-329454153647/500000000000 : ℚ)) (t := (24971914792881/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_31 :
    Real.log 2 * nodeT 43 * nodeT 31 ≤
      Real.binEntropy (nodeX 43 * nodeX 31 + nodeF 43 * nodeF 31) := by
  have hp : Real.log ((48645430293809/100000000000000 : ℚ) : ℝ) ≤ ((-144122462401/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51354569706191/100000000000000 : ℚ) : ℝ) ≤ ((-166604065553/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48645430293809/100000000000000 : ℚ)) (a := (-144122462401/200000000000 : ℚ))
      (b := (-166604065553/250000000000 : ℚ)) (t := (390238074289/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_32 :
    Real.log 2 * nodeT 43 * nodeT 32 ≤
      Real.binEntropy (nodeX 43 * nodeX 32 + nodeF 43 * nodeF 32) := by
  have hp : Real.log ((12258112645267/25000000000000 : ℚ) : ℝ) ≤ ((-712687850313/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12741887354733/25000000000000 : ℚ) : ℝ) ≤ ((-673981041679/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12258112645267/25000000000000 : ℚ)) (a := (-712687850313/1000000000000 : ℚ))
      (b := (-673981041679/1000000000000 : ℚ)) (t := (249766554569/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_33 :
    Real.log 2 * nodeT 43 * nodeT 33 ≤
      Real.binEntropy (nodeX 43 * nodeX 33 + nodeF 43 * nodeF 33) := by
  have hp : Real.log ((49225961450237/100000000000000 : ℚ) : ℝ) ≤ ((-708749029903/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50774038549763/100000000000000 : ℚ) : ℝ) ≤ ((-338892507101/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49225961450237/100000000000000 : ℚ)) (a := (-708749029903/1000000000000 : ℚ))
      (b := (-338892507101/500000000000 : ℚ)) (t := (24976950187329/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_34 :
    Real.log 2 * nodeT 43 * nodeT 34 ≤
      Real.binEntropy (nodeX 43 * nodeX 34 + nodeF 43 * nodeF 34) := by
  have hp : Real.log ((49419470868327/100000000000000 : ℚ) : ℝ) ≤ ((-352412846157/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50580529131673/100000000000000 : ℚ) : ℝ) ≤ ((-136320696703/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49419470868327/100000000000000 : ℚ)) (a := (-352412846157/500000000000 : ℚ))
      (b := (-136320696703/200000000000 : ℚ)) (t := (24977090059397/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_35 :
    Real.log 2 * nodeT 43 * nodeT 35 ≤
      Real.binEntropy (nodeX 43 * nodeX 35 + nodeF 43 * nodeF 35) := by
  have hp : Real.log ((24903245577793/50000000000000 : ℚ) : ℝ) ≤ ((-348512432979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25096754422207/50000000000000 : ℚ) : ℝ) ≤ ((-10770069899/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24903245577793/50000000000000 : ℚ)) (a := (-348512432979/500000000000 : ℚ))
      (b := (-10770069899/15625000000 : ℚ)) (t := (49954305004569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_36 :
    Real.log 2 * nodeT 43 * nodeT 36 ≤
      Real.binEntropy (nodeX 43 * nodeX 36 + nodeF 43 * nodeF 36) := by
  have hp : Real.log ((25096754995883/50000000000000 : ℚ) : ℝ) ≤ ((-689284450677/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24903245004117/50000000000000 : ℚ) : ℝ) ≤ ((-139404977799/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25096754995883/50000000000000 : ℚ)) (a := (-689284450677/1000000000000 : ℚ))
      (b := (-139404977799/200000000000 : ℚ)) (t := (49954305004569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_37 :
    Real.log 2 * nodeT 43 * nodeT 37 ≤
      Real.binEntropy (nodeX 43 * nodeX 37 + nodeF 43 * nodeF 37) := by
  have hp : Real.log ((2023221211161/4000000000000 : ℚ) : ℝ) ≤ ((-681603460831/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1976778788839/4000000000000 : ℚ) : ℝ) ≤ ((-704825715531/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2023221211161/4000000000000 : ℚ)) (a := (-681603460831/1000000000000 : ℚ))
      (b := (-704825715531/1000000000000 : ℚ)) (t := (24977090059397/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_38 :
    Real.log 2 * nodeT 43 * nodeT 38 ≤
      Real.binEntropy (nodeX 43 * nodeX 38 + nodeF 43 * nodeF 38) := by
  have hp : Real.log ((12741887641571/25000000000000 : ℚ) : ℝ) ≤ ((-21061906849/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12258112358429/25000000000000 : ℚ) : ℝ) ≤ ((-712687873713/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12741887641571/25000000000000 : ℚ)) (a := (-21061906849/31250000000 : ℚ))
      (b := (-712687873713/1000000000000 : ℚ)) (t := (249766554569/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_39 :
    Real.log 2 * nodeT 43 * nodeT 39 ≤
      Real.binEntropy (nodeX 43 * nodeX 39 + nodeF 43 * nodeF 39) := by
  have hp : Real.log ((25580529992187/50000000000000 : ℚ) : ℝ) ≤ ((-335095745241/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24419470007813/50000000000000 : ℚ) : ℝ) ≤ ((-716642240179/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25580529992187/50000000000000 : ℚ)) (a := (-335095745241/500000000000 : ℚ))
      (b := (-716642240179/1000000000000 : ℚ)) (t := (9990447379227/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_40 :
    Real.log 2 * nodeT 43 * nodeT 40 ≤
      Real.binEntropy (nodeX 43 * nodeX 40 + nodeF 43 * nodeF 40) := by
  have hp : Real.log ((51354570853543/100000000000000 : ℚ) : ℝ) ≤ ((-666416239871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48645429146457/100000000000000 : ℚ) : ℝ) ≤ ((-720612335591/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51354570853543/100000000000000 : ℚ)) (a := (-666416239871/1000000000000 : ℚ))
      (b := (-720612335591/1000000000000 : ℚ)) (t := (390238074289/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_41 :
    Real.log 2 * nodeT 43 * nodeT 41 ≤
      Real.binEntropy (nodeX 43 * nodeX 41 + nodeF 43 * nodeF 41) := by
  have hp : Real.log ((51741589689723/100000000000000 : ℚ) : ℝ) ≤ ((-2059088391/3125000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48258410310277/100000000000000 : ℚ) : ℝ) ≤ ((-728600066441/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51741589689723/100000000000000 : ℚ)) (a := (-2059088391/3125000000 : ℚ))
      (b := (-728600066441/1000000000000 : ℚ)) (t := (24971914792881/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_42 :
    Real.log 2 * nodeT 43 * nodeT 42 ≤
      Real.binEntropy (nodeX 43 * nodeX 42 + nodeF 43 * nodeF 42) := by
  have hp : Real.log ((26064304988491/50000000000000 : ℚ) : ℝ) ≤ ((-651456252111/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23935695011509/50000000000000 : ℚ) : ℝ) ≤ ((-368326072773/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26064304988491/50000000000000 : ℚ)) (a := (-651456252111/1000000000000 : ℚ))
      (b := (-368326072773/500000000000 : ℚ)) (t := (49930916396627/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_43_43 :
    Real.log 2 * nodeT 43 * nodeT 43 ≤
      Real.binEntropy (nodeX 43 * nodeX 43 + nodeF 43 * nodeF 43) := by
  have hp : Real.log ((52515630264241/100000000000000 : ℚ) : ℝ) ≤ ((-322029670689/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47484369735759/100000000000000 : ℚ) : ℝ) ≤ ((-74476958729/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (52515630264241/100000000000000 : ℚ)) (a := (-322029670689/500000000000 : ℚ))
      (b := (-74476958729/100000000000 : ℚ)) (t := (24954330875761/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_43 (j : ℕ) (hj : j ≤ 43) :
    Real.log 2 * nodeT 43 * nodeT j ≤
      Real.binEntropy (nodeX 43 * nodeX j + nodeF 43 * nodeF j) := by
  interval_cases j
  · exact pair_43_00
  · exact pair_43_01
  · exact pair_43_02
  · exact pair_43_03
  · exact pair_43_04
  · exact pair_43_05
  · exact pair_43_06
  · exact pair_43_07
  · exact pair_43_08
  · exact pair_43_09
  · exact pair_43_10
  · exact pair_43_11
  · exact pair_43_12
  · exact pair_43_13
  · exact pair_43_14
  · exact pair_43_15
  · exact pair_43_16
  · exact pair_43_17
  · exact pair_43_18
  · exact pair_43_19
  · exact pair_43_20
  · exact pair_43_21
  · exact pair_43_22
  · exact pair_43_23
  · exact pair_43_24
  · exact pair_43_25
  · exact pair_43_26
  · exact pair_43_27
  · exact pair_43_28
  · exact pair_43_29
  · exact pair_43_30
  · exact pair_43_31
  · exact pair_43_32
  · exact pair_43_33
  · exact pair_43_34
  · exact pair_43_35
  · exact pair_43_36
  · exact pair_43_37
  · exact pair_43_38
  · exact pair_43_39
  · exact pair_43_40
  · exact pair_43_41
  · exact pair_43_42
  · exact pair_43_43

end Frankl.Certificate
