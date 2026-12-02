import Frankl.CertificateNodes.Row43

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_45_00 :
    Real.log 2 * nodeT 45 * nodeT 0 ≤
      Real.binEntropy (nodeX 45 * nodeX 0 + nodeF 45 * nodeF 0) := by
  have h : 0 ≤ nodeX 45 * nodeX 0 + nodeF 45 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 45 * nodeX 0 + nodeF 45 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_45_01 :
    Real.log 2 * nodeT 45 * nodeT 1 ≤
      Real.binEntropy (nodeX 45 * nodeX 1 + nodeF 45 * nodeF 1) := by
  have hp : Real.log ((836721/40000000 : ℚ) : ℝ) ≤ ((-241696503219/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39163279/40000000 : ℚ) : ℝ) ≤ ((-2642488319/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/40000000 : ℚ)) (a := (-241696503219/62500000000 : ℚ))
      (b := (-2642488319/125000000000 : ℚ)) (t := (2294314269/19531250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_02 :
    Real.log 2 * nodeT 45 * nodeT 2 ≤
      Real.binEntropy (nodeX 45 * nodeX 2 + nodeF 45 * nodeF 2) := by
  have hp : Real.log ((836721/20000000 : ℚ) : ℝ) ≤ ((-99187402217/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19163279/20000000 : ℚ) : ℝ) ≤ ((-42736377863/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/20000000 : ℚ)) (a := (-99187402217/31250000000 : ℚ))
      (b := (-42736377863/1000000000000 : ℚ)) (t := (1297972689/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_03 :
    Real.log 2 * nodeT 45 * nodeT 3 ≤
      Real.binEntropy (nodeX 45 * nodeX 3 + nodeF 45 * nodeF 3) := by
  have hp : Real.log ((2510163/40000000 : ℚ) : ℝ) ≤ ((-692132940709/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37489837/40000000 : ℚ) : ℝ) ≤ ((-32404785599/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2510163/40000000 : ℚ)) (a := (-692132940709/250000000000 : ℚ))
      (b := (-32404785599/500000000000 : ℚ)) (t := (23254129119/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_04 :
    Real.log 2 * nodeT 45 * nodeT 4 ≤
      Real.binEntropy (nodeX 45 * nodeX 4 + nodeF 45 * nodeF 4) := by
  have hp : Real.log ((836721/10000000 : ℚ) : ℝ) ≤ ((-155053105649/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9163279/10000000 : ℚ) : ℝ) ≤ ((-2730656529/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/10000000 : ℚ)) (a := (-155053105649/62500000000 : ℚ))
      (b := (-2730656529/31250000000 : ℚ)) (t := (146600125269/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_05 :
    Real.log 2 * nodeT 45 * nodeT 5 ≤
      Real.binEntropy (nodeX 45 * nodeX 5 + nodeF 45 * nodeF 5) := by
  have hp : Real.log ((836721/8000000 : ℚ) : ℝ) ≤ ((-225770613907/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7163279/8000000 : ℚ) : ℝ) ≤ ((-55236852321/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/8000000 : ℚ)) (a := (-225770613907/100000000000 : ℚ))
      (b := (-55236852321/500000000000 : ℚ)) (t := (21824636223/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_06 :
    Real.log 2 * nodeT 45 * nodeT 6 ≤
      Real.binEntropy (nodeX 45 * nodeX 6 + nodeF 45 * nodeF 6) := by
  have hp : Real.log ((2510163/20000000 : ℚ) : ℝ) ≤ ((-518846145569/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17489837/20000000 : ℚ) : ℝ) ≤ ((-5364492167/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2510163/20000000 : ℚ)) (a := (-518846145569/250000000000 : ℚ))
      (b := (-5364492167/40000000000 : ℚ)) (t := (100287705063/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_07 :
    Real.log 2 * nodeT 45 * nodeT 7 ≤
      Real.binEntropy (nodeX 45 * nodeX 7 + nodeF 45 * nodeF 7) := by
  have hp : Real.log ((5857047/40000000 : ℚ) : ℝ) ≤ ((-1921233902449/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((34142953/40000000 : ℚ) : ℝ) ≤ ((-158323243707/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5857047/40000000 : ℚ)) (a := (-1921233902449/1000000000000 : ℚ))
      (b := (-158323243707/1000000000000 : ℚ)) (t := (224734354611/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_08 :
    Real.log 2 * nodeT 45 * nodeT 8 ≤
      Real.binEntropy (nodeX 45 * nodeX 8 + nodeF 45 * nodeF 8) := by
  have hp : Real.log ((836721/5000000 : ℚ) : ℝ) ≤ ((-6983212929/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4163279/5000000 : ℚ) : ℝ) ≤ ((-183134927487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/5000000 : ℚ)) (a := (-6983212929/3906250000 : ℚ))
      (b := (-183134927487/1000000000000 : ℚ)) (t := (246273107847/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_09 :
    Real.log 2 * nodeT 45 * nodeT 9 ≤
      Real.binEntropy (nodeX 45 * nodeX 9 + nodeF 45 * nodeF 9) := by
  have hp : Real.log ((7530489/40000000 : ℚ) : ℝ) ≤ ((-208739934271/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((32469511/40000000 : ℚ) : ℝ) ≤ ((-41715585633/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7530489/40000000 : ℚ)) (a := (-208739934271/125000000000 : ℚ))
      (b := (-41715585633/200000000000 : ℚ)) (t := (528480545541/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_10 :
    Real.log 2 * nodeT 45 * nodeT 10 ≤
      Real.binEntropy (nodeX 45 * nodeX 10 + nodeF 45 * nodeF 10) := by
  have hp : Real.log ((836721/4000000 : ℚ) : ℝ) ≤ ((-156455895851/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3163279/4000000 : ℚ) : ℝ) ≤ ((-46937042657/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/4000000 : ℚ)) (a := (-156455895851/100000000000 : ℚ))
      (b := (-46937042657/200000000000 : ℚ)) (t := (280715498037/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_11 :
    Real.log 2 * nodeT 45 * nodeT 11 ≤
      Real.binEntropy (nodeX 45 * nodeX 11 + nodeF 45 * nodeF 11) := by
  have hp : Real.log ((9203931/40000000 : ℚ) : ℝ) ≤ ((-734624389353/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((30796069/40000000 : ℚ) : ℝ) ≤ ((-130746201073/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9203931/40000000 : ℚ)) (a := (-734624389353/500000000000 : ℚ))
      (b := (-130746201073/500000000000 : ℚ)) (t := (591632229903/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_12 :
    Real.log 2 * nodeT 45 * nodeT 12 ≤
      Real.binEntropy (nodeX 45 * nodeX 12 + nodeF 45 * nodeF 12) := by
  have hp : Real.log ((2510163/10000000 : ℚ) : ℝ) ≤ ((-345559350429/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7489837/10000000 : ℚ) : ℝ) ≤ ((-4516219657/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2510163/10000000 : ℚ)) (a := (-345559350429/250000000000 : ℚ))
      (b := (-4516219657/15625000000 : ℚ)) (t := (619273302453/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_13 :
    Real.log 2 * nodeT 45 * nodeT 13 ≤
      Real.binEntropy (nodeX 45 * nodeX 13 + nodeF 45 * nodeF 13) := by
  have hp : Real.log ((10877373/40000000 : ℚ) : ℝ) ≤ ((-1302194694043/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29122627/40000000 : ℚ) : ℝ) ≤ ((-317364021939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (10877373/40000000 : ℚ)) (a := (-1302194694043/1000000000000 : ℚ))
      (b := (-317364021939/1000000000000 : ℚ)) (t := (322254366213/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_14 :
    Real.log 2 * nodeT 45 * nodeT 14 ≤
      Real.binEntropy (nodeX 45 * nodeX 14 + nodeF 45 * nodeF 14) := by
  have hp : Real.log ((5857047/20000000 : ℚ) : ℝ) ≤ ((-1228086721889/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((14142953/20000000 : ℚ) : ℝ) ≤ ((-86628948679/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5857047/20000000 : ℚ)) (a := (-1228086721889/1000000000000 : ℚ))
      (b := (-86628948679/250000000000 : ℚ)) (t := (333733187931/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_15 :
    Real.log 2 * nodeT 45 * nodeT 15 ≤
      Real.binEntropy (nodeX 45 * nodeX 15 + nodeF 45 * nodeF 15) := by
  have hp : Real.log ((2510163/8000000 : ℚ) : ℝ) ≤ ((-579546925201/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5489837/8000000 : ℚ) : ℝ) ≤ ((-188271488471/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2510163/8000000 : ℚ)) (a := (-579546925201/500000000000 : ℚ))
      (b := (-188271488471/500000000000 : ℚ)) (t := (688252883409/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_16 :
    Real.log 2 * nodeT 45 * nodeT 16 ≤
      Real.binEntropy (nodeX 45 * nodeX 16 + nodeF 45 * nodeF 16) := by
  have hp : Real.log ((836721/2500000 : ℚ) : ℝ) ≤ ((-218911065853/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1663279/2500000 : ℚ) : ℝ) ≤ ((-636718401/1562500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/2500000 : ℚ)) (a := (-218911065853/200000000000 : ℚ))
      (b := (-636718401/1562500000 : ℚ)) (t := (141391550859/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_17 :
    Real.log 2 * nodeT 45 * nodeT 17 ≤
      Real.binEntropy (nodeX 45 * nodeX 17 + nodeF 45 * nodeF 17) := by
  have hp : Real.log ((14224257/40000000 : ℚ) : ℝ) ≤ ((-129241338431/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25775743/40000000 : ℚ) : ℝ) ≤ ((-439445598241/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14224257/40000000 : ℚ)) (a := (-129241338431/125000000000 : ℚ))
      (b := (-439445598241/1000000000000 : ℚ)) (t := (723656532729/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_18 :
    Real.log 2 * nodeT 45 * nodeT 18 ≤
      Real.binEntropy (nodeX 45 * nodeX 18 + nodeF 45 * nodeF 18) := by
  have hp : Real.log ((7530489/20000000 : ℚ) : ℝ) ≤ ((-122096536701/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12469511/20000000 : ℚ) : ℝ) ≤ ((-472445728741/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7530489/20000000 : ℚ)) (a := (-122096536701/125000000000 : ℚ))
      (b := (-472445728741/1000000000000 : ℚ)) (t := (184603150251/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_19 :
    Real.log 2 * nodeT 45 * nodeT 19 ≤
      Real.binEntropy (nodeX 45 * nodeX 19 + nodeF 45 * nodeF 19) := by
  have hp : Real.log ((15897699/40000000 : ℚ) : ℝ) ≤ ((-461352536169/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24102301/40000000 : ℚ) : ℝ) ≤ ((-506572140993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (15897699/40000000 : ℚ)) (a := (-461352536169/500000000000 : ℚ))
      (b := (-506572140993/1000000000000 : ℚ)) (t := (150255872481/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_20 :
    Real.log 2 * nodeT 45 * nodeT 20 ≤
      Real.binEntropy (nodeX 45 * nodeX 20 + nodeF 45 * nodeF 20) := by
  have hp : Real.log ((836721/2000000 : ℚ) : ℝ) ≤ ((-17428235559/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1163279/2000000 : ℚ) : ℝ) ≤ ((-135476109743/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (836721/2000000 : ℚ)) (a := (-17428235559/20000000000 : ℚ))
      (b := (-135476109743/250000000000 : ℚ)) (t := (152460297717/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_21 :
    Real.log 2 * nodeT 45 * nodeT 21 ≤
      Real.binEntropy (nodeX 45 * nodeX 21 + nodeF 45 * nodeF 21) := by
  have hp : Real.log ((17347699/40000000 : ℚ) : ℝ) ≤ ((-835419578991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22652301/40000000 : ℚ) : ℝ) ≤ ((-568618017937/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17347699/40000000 : ℚ)) (a := (-835419578991/1000000000000 : ℚ))
      (b := (-568618017937/1000000000000 : ℚ)) (t := (385053822777/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_22 :
    Real.log 2 * nodeT 45 * nodeT 22 ≤
      Real.binEntropy (nodeX 45 * nodeX 22 + nodeF 45 * nodeF 22) := by
  have hp : Real.log ((43675887/100000000 : ℚ) : ℝ) ≤ ((-828374021069/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((56324113/100000000 : ℚ) : ℝ) ≤ ((-287023723841/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (43675887/100000000 : ℚ)) (a := (-828374021069/1000000000000 : ℚ))
      (b := (-287023723841/500000000000 : ℚ)) (t := (385670494287/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_23 :
    Real.log 2 * nodeT 45 * nodeT 23 ≤
      Real.binEntropy (nodeX 45 * nodeX 23 + nodeF 45 * nodeF 23) := by
  have hp : Real.log ((22144583/50000000 : ℚ) : ℝ) ≤ ((-814430098663/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27855417/50000000 : ℚ) : ℝ) ≤ ((-292497775841/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (22144583/50000000 : ℚ)) (a := (-814430098663/1000000000000 : ℚ))
      (b := (-292497775841/500000000000 : ℚ)) (t := (96687466083/97656250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_24 :
    Real.log 2 * nodeT 45 * nodeT 24 ≤
      Real.binEntropy (nodeX 45 * nodeX 24 + nodeF 45 * nodeF 24) := by
  have hp : Real.log ((8980489/20000000 : ℚ) : ℝ) ≤ ((-100084742297/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11019511/20000000 : ℚ) : ℝ) ≤ ((-149016211169/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8980489/20000000 : ℚ)) (a := (-100084742297/125000000000 : ℚ))
      (b := (-149016211169/250000000000 : ℚ)) (t := (775298522817/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_25 :
    Real.log 2 * nodeT 45 * nodeT 25 ≤
      Real.binEntropy (nodeX 45 * nodeX 25 + nodeF 45 * nodeF 25) := by
  have hp : Real.log ((11378931/25000000 : ℚ) : ℝ) ≤ ((-78711233731/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13621069/25000000 : ℚ) : ℝ) ≤ ((-121451607941/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11378931/25000000 : ℚ)) (a := (-78711233731/100000000000 : ℚ))
      (b := (-121451607941/200000000000 : ℚ)) (t := (388355471127/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_26 :
    Real.log 2 * nodeT 45 * nodeT 26 ≤
      Real.binEntropy (nodeX 45 * nodeX 26 + nodeF 45 * nodeF 26) := by
  have hp : Real.log ((46129003/100000000 : ℚ) : ℝ) ≤ ((-386864150741/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53870997/100000000 : ℚ) : ℝ) ≤ ((-123715588389/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (46129003/100000000 : ℚ)) (a := (-386864150741/500000000000 : ℚ))
      (b := (-123715588389/200000000000 : ℚ)) (t := (388912892277/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_27 :
    Real.log 2 * nodeT 45 * nodeT 27 ≤
      Real.binEntropy (nodeX 45 * nodeX 27 + nodeF 45 * nodeF 27) := by
  have hp : Real.log ((18574257/40000000 : ℚ) : ℝ) ≤ ((-767102864307/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21425743/40000000 : ℚ) : ℝ) ≤ ((-124857262223/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (18574257/40000000 : ℚ)) (a := (-767102864307/1000000000000 : ℚ))
      (b := (-124857262223/200000000000 : ℚ)) (t := (778284663/781250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_28 :
    Real.log 2 * nodeT 45 * nodeT 28 ≤
      Real.binEntropy (nodeX 45 * nodeX 28 + nodeF 45 * nodeF 28) := by
  have hp : Real.log ((23371141/50000000 : ℚ) : ℝ) ≤ ((-190130258697/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26628859/50000000 : ℚ) : ℝ) ≤ ((-630027452931/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23371141/50000000 : ℚ)) (a := (-190130258697/250000000000 : ℚ))
      (b := (-630027452931/1000000000000 : ℚ)) (t := (389324838201/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_29 :
    Real.log 2 * nodeT 45 * nodeT 29 ≤
      Real.binEntropy (nodeX 45 * nodeX 29 + nodeF 45 * nodeF 29) := by
  have hp : Real.log ((47355561/100000000 : ℚ) : ℝ) ≤ ((-747485928687/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((52644439/100000000 : ℚ) : ℝ) ≤ ((-128321915003/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (47355561/100000000 : ℚ)) (a := (-747485928687/1000000000000 : ℚ))
      (b := (-128321915003/200000000000 : ℚ)) (t := (77921473773/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_30 :
    Real.log 2 * nodeT 45 * nodeT 30 ≤
      Real.binEntropy (nodeX 45 * nodeX 30 + nodeF 45 * nodeF 30) := by
  have hp : Real.log ((4785650565171/10000000000000 : ℚ) : ℝ) ≤ ((-184240779511/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5214349434829/10000000000000 : ℚ) : ℝ) ≤ ((-325585380577/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4785650565171/10000000000000 : ℚ)) (a := (-184240779511/250000000000 : ℚ))
      (b := (-325585380577/500000000000 : ℚ)) (t := (389723218911/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_31 :
    Real.log 2 * nodeT 45 * nodeT 31 ≤
      Real.binEntropy (nodeX 45 * nodeX 31 + nodeF 45 * nodeF 31) := by
  have hp : Real.log ((4833283704991/10000000000000 : ℚ) : ℝ) ≤ ((-363529500109/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5166716295009/10000000000000 : ℚ) : ℝ) ≤ ((-330173876147/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4833283704991/10000000000000 : ℚ)) (a := (-363529500109/500000000000 : ℚ))
      (b := (-330173876147/500000000000 : ℚ)) (t := (6090235359/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_32 :
    Real.log 2 * nodeT 45 * nodeT 32 ≤
      Real.binEntropy (nodeX 45 * nodeX 32 + nodeF 45 * nodeF 32) := by
  have hp : Real.log ((1220229239133/2500000000000 : ℚ) : ℝ) ≤ ((-89656498731/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1279770760867/2500000000000 : ℚ) : ℝ) ≤ ((-669609763051/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1220229239133/2500000000000 : ℚ)) (a := (-89656498731/125000000000 : ℚ))
      (b := (-669609763051/1000000000000 : ℚ)) (t := (3897972039/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_33 :
    Real.log 2 * nodeT 45 * nodeT 33 ≤
      Real.binEntropy (nodeX 45 * nodeX 33 + nodeF 45 * nodeF 33) := by
  have hp : Real.log ((4904733638163/10000000000000 : ℚ) : ℝ) ≤ ((-356192152797/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5095266361837/10000000000000 : ℚ) : ℝ) ≤ ((-674273148617/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4904733638163/10000000000000 : ℚ)) (a := (-356192152797/500000000000 : ℚ))
      (b := (-674273148617/1000000000000 : ℚ)) (t := (389801803599/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_34 :
    Real.log 2 * nodeT 45 * nodeT 34 ≤
      Real.binEntropy (nodeX 45 * nodeX 34 + nodeF 45 * nodeF 34) := by
  have hp : Real.log ((4928550208073/10000000000000 : ℚ) : ℝ) ≤ ((-353770111813/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5071449791927/10000000000000 : ℚ) : ℝ) ≤ ((-543166689/800000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4928550208073/10000000000000 : ℚ)) (a := (-353770111813/500000000000 : ℚ))
      (b := (-543166689/800000000 : ℚ)) (t := (389803986507/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_35 :
    Real.log 2 * nodeT 45 * nodeT 35 ≤
      Real.binEntropy (nodeX 45 * nodeX 35 + nodeF 45 * nodeF 35) := by
  have hp : Real.log ((2488091729807/5000000000000 : ℚ) : ℝ) ≤ ((-34896093467/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2511908270193/5000000000000 : ℚ) : ℝ) ≤ ((-344197590567/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2488091729807/5000000000000 : ℚ)) (a := (-34896093467/50000000000 : ℚ))
      (b := (-344197590567/500000000000 : ℚ)) (t := (779609922039/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_36 :
    Real.log 2 * nodeT 45 * nodeT 36 ≤
      Real.binEntropy (nodeX 45 * nodeX 36 + nodeF 45 * nodeF 36) := by
  have hp : Real.log ((2511908299717/5000000000000 : ℚ) : ℝ) ≤ ((-688395169381/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2488091700283/5000000000000 : ℚ) : ℝ) ≤ ((-348960940603/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2511908299717/5000000000000 : ℚ)) (a := (-688395169381/1000000000000 : ℚ))
      (b := (-348960940603/500000000000 : ℚ)) (t := (779609922039/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_37 :
    Real.log 2 * nodeT 45 * nodeT 37 ≤
      Real.binEntropy (nodeX 45 * nodeX 37 + nodeF 45 * nodeF 37) := by
  have hp : Real.log ((202857994039/400000000000 : ℚ) : ℝ) ≤ ((-339479174803/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((197142005961/400000000000 : ℚ) : ℝ) ≤ ((-707540235607/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (202857994039/400000000000 : ℚ)) (a := (-339479174803/500000000000 : ℚ))
      (b := (-707540235607/1000000000000 : ℚ)) (t := (389803986507/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_38 :
    Real.log 2 * nodeT 45 * nodeT 38 ≤
      Real.binEntropy (nodeX 45 * nodeX 38 + nodeF 45 * nodeF 38) := by
  have hp : Real.log ((1279770775629/2500000000000 : ℚ) : ℝ) ≤ ((-167402437879/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1220229224371/2500000000000 : ℚ) : ℝ) ≤ ((-358626000973/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1279770775629/2500000000000 : ℚ)) (a := (-167402437879/250000000000 : ℚ))
      (b := (-358626000973/500000000000 : ℚ)) (t := (3897972039/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_39 :
    Real.log 2 * nodeT 45 * nodeT 39 ≤
      Real.binEntropy (nodeX 45 * nodeX 39 + nodeF 45 * nodeF 39) := by
  have hp : Real.log ((2571449836213/5000000000000 : ℚ) : ℝ) ≤ ((-332484016993/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2428550163787/5000000000000 : ℚ) : ℝ) ≤ ((-180535868389/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2571449836213/5000000000000 : ℚ)) (a := (-332484016993/500000000000 : ℚ))
      (b := (-180535868389/250000000000 : ℚ)) (t := (155915529237/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_40 :
    Real.log 2 * nodeT 45 * nodeT 40 ≤
      Real.binEntropy (nodeX 45 * nodeX 40 + nodeF 45 * nodeF 40) := by
  have hp : Real.log ((5166716354057/10000000000000 : ℚ) : ℝ) ≤ ((-132069548173/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4833283645943/10000000000000 : ℚ) : ℝ) ≤ ((-145411802487/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5166716354057/10000000000000 : ℚ)) (a := (-132069548173/200000000000 : ℚ))
      (b := (-145411802487/200000000000 : ℚ)) (t := (6090235359/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_41 :
    Real.log 2 * nodeT 45 * nodeT 41 ≤
      Real.binEntropy (nodeX 45 * nodeX 41 + nodeF 45 * nodeF 41) := by
  have hp : Real.log ((5214349493877/10000000000000 : ℚ) : ℝ) ≤ ((-65117074983/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4785650506123/10000000000000 : ℚ) : ℝ) ≤ ((-368481565191/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5214349493877/10000000000000 : ℚ)) (a := (-65117074983/100000000000 : ℚ))
      (b := (-368481565191/500000000000 : ℚ)) (t := (389723218911/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_42 :
    Real.log 2 * nodeT 45 * nodeT 42 ≤
      Real.binEntropy (nodeX 45 * nodeX 42 + nodeF 45 * nodeF 42) := by
  have hp : Real.log ((2630991372709/5000000000000 : ℚ) : ℝ) ≤ ((-64207718947/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2369008627291/5000000000000 : ℚ) : ℝ) ≤ ((-746966345517/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2630991372709/5000000000000 : ℚ)) (a := (-64207718947/100000000000 : ℚ))
      (b := (-746966345517/1000000000000 : ℚ)) (t := (779244908637/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_43 :
    Real.log 2 * nodeT 45 * nodeT 43 ≤
      Real.binEntropy (nodeX 45 * nodeX 43 + nodeF 45 * nodeF 43) := by
  have hp : Real.log ((5309615996959/10000000000000 : ℚ) : ℝ) ≤ ((-633065577309/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4690384003041/10000000000000 : ℚ) : ℝ) ≤ ((-757070636903/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5309615996959/10000000000000 : ℚ)) (a := (-633065577309/1000000000000 : ℚ))
      (b := (-757070636903/1000000000000 : ℚ)) (t := (389448796191/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_44 :
    Real.log 2 * nodeT 45 * nodeT 44 ≤
      Real.binEntropy (nodeX 45 * nodeX 44 + nodeF 45 * nodeF 44) := by
  have hp : Real.log ((10714498497/20000000000 : ℚ) : ℝ) ≤ ((-624134449547/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9285501503/20000000000 : ℚ) : ℝ) ≤ ((-383639034017/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (10714498497/20000000000 : ℚ)) (a := (-624134449547/1000000000000 : ℚ))
      (b := (-383639034017/500000000000 : ℚ)) (t := (778346330151/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_45_45 :
    Real.log 2 * nodeT 45 * nodeT 45 ≤
      Real.binEntropy (nodeX 45 * nodeX 45 + nodeF 45 * nodeF 45) := by
  have hp : Real.log ((538106581841/1000000000000 : ℚ) : ℝ) ≤ ((-309849315463/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((461893418159/1000000000000 : ℚ) : ℝ) ≤ ((-772421111137/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (538106581841/1000000000000 : ℚ)) (a := (-309849315463/500000000000 : ℚ))
      (b := (-772421111137/1000000000000 : ℚ)) (t := (6077917521/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_45 (j : ℕ) (hj : j ≤ 45) :
    Real.log 2 * nodeT 45 * nodeT j ≤
      Real.binEntropy (nodeX 45 * nodeX j + nodeF 45 * nodeF j) := by
  interval_cases j
  · exact pair_45_00
  · exact pair_45_01
  · exact pair_45_02
  · exact pair_45_03
  · exact pair_45_04
  · exact pair_45_05
  · exact pair_45_06
  · exact pair_45_07
  · exact pair_45_08
  · exact pair_45_09
  · exact pair_45_10
  · exact pair_45_11
  · exact pair_45_12
  · exact pair_45_13
  · exact pair_45_14
  · exact pair_45_15
  · exact pair_45_16
  · exact pair_45_17
  · exact pair_45_18
  · exact pair_45_19
  · exact pair_45_20
  · exact pair_45_21
  · exact pair_45_22
  · exact pair_45_23
  · exact pair_45_24
  · exact pair_45_25
  · exact pair_45_26
  · exact pair_45_27
  · exact pair_45_28
  · exact pair_45_29
  · exact pair_45_30
  · exact pair_45_31
  · exact pair_45_32
  · exact pair_45_33
  · exact pair_45_34
  · exact pair_45_35
  · exact pair_45_36
  · exact pair_45_37
  · exact pair_45_38
  · exact pair_45_39
  · exact pair_45_40
  · exact pair_45_41
  · exact pair_45_42
  · exact pair_45_43
  · exact pair_45_44
  · exact pair_45_45

end Frankl.Certificate
