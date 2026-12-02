import Frankl.CertificateNodes.Row28

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_30_00 :
    Real.log 2 * nodeT 30 * nodeT 0 ≤
      Real.binEntropy (nodeX 30 * nodeX 0 + nodeF 30 * nodeF 0) := by
  have h : 0 ≤ nodeX 30 * nodeX 0 + nodeF 30 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 30 * nodeX 0 + nodeF 30 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_30_01 :
    Real.log 2 * nodeT 30 * nodeT 1 ≤
      Real.binEntropy (nodeX 30 * nodeX 1 + nodeF 30 * nodeF 1) := by
  have hp : Real.log ((9899451/400000000 : ℚ) : ℝ) ≤ ((-3698985246047/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((390100549/400000000 : ℚ) : ℝ) ≤ ((-25060023261/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/400000000 : ℚ)) (a := (-3698985246047/1000000000000 : ℚ))
      (b := (-25060023261/1000000000000 : ℚ)) (t := (147114128979/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_02 :
    Real.log 2 * nodeT 30 * nodeT 2 ≤
      Real.binEntropy (nodeX 30 * nodeX 2 + nodeF 30 * nodeF 2) := by
  have hp : Real.log ((9899451/200000000 : ℚ) : ℝ) ≤ ((-3005838065487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((190100549/200000000 : ℚ) : ℝ) ≤ ((-50764229101/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/200000000 : ℚ)) (a := (-3005838065487/1000000000000 : ℚ))
      (b := (-50764229101/1000000000000 : ℚ)) (t := (83227535199/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_03 :
    Real.log 2 * nodeT 30 * nodeT 3 ≤
      Real.binEntropy (nodeX 30 * nodeX 3 + nodeF 30 * nodeF 3) := by
  have hp : Real.log ((29698353/400000000 : ℚ) : ℝ) ≤ ((-2600372957379/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((370301647/400000000 : ℚ) : ℝ) ≤ ((-1542932229/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29698353/400000000 : ℚ)) (a := (-2600372957379/1000000000000 : ℚ))
      (b := (-1542932229/20000000000 : ℚ)) (t := (1491082105329/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_04 :
    Real.log 2 * nodeT 30 * nodeT 4 ≤
      Real.binEntropy (nodeX 30 * nodeX 4 + nodeF 30 * nodeF 4) := by
  have hp : Real.log ((9899451/100000000 : ℚ) : ℝ) ≤ ((-2312690884927/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((90100549/100000000 : ℚ) : ℝ) ≤ ((-104243928159/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/100000000 : ℚ)) (a := (-2312690884927/1000000000000 : ℚ))
      (b := (-104243928159/1000000000000 : ℚ)) (t := (9400172429979/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_05 :
    Real.log 2 * nodeT 30 * nodeT 5 ≤
      Real.binEntropy (nodeX 30 * nodeX 5 + nodeF 30 * nodeF 5) := by
  have hp : Real.log ((9899451/80000000 : ℚ) : ℝ) ≤ ((-2089547333613/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70100549/80000000 : ℚ) : ℝ) ≤ ((-132096008991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/80000000 : ℚ)) (a := (-2089547333613/1000000000000 : ℚ))
      (b := (-132096008991/1000000000000 : ℚ)) (t := (1399421339793/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_06 :
    Real.log 2 * nodeT 30 * nodeT 6 ≤
      Real.binEntropy (nodeX 30 * nodeX 6 + nodeF 30 * nodeF 6) := by
  have hp : Real.log ((29698353/200000000 : ℚ) : ℝ) ≤ ((-1907225776819/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((170301647/200000000 : ℚ) : ℝ) ≤ ((-80373053877/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29698353/200000000 : ℚ)) (a := (-1907225776819/1000000000000 : ℚ))
      (b := (-80373053877/500000000000 : ℚ)) (t := (6430565584233/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_07 :
    Real.log 2 * nodeT 30 * nodeT 7 ≤
      Real.binEntropy (nodeX 30 * nodeX 7 + nodeF 30 * nodeF 7) := by
  have hp : Real.log ((69296157/400000000 : ℚ) : ℝ) ≤ ((-54783596781/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((330703843/400000000 : ℚ) : ℝ) ≤ ((-9512065319/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (69296157/400000000 : ℚ)) (a := (-54783596781/31250000000 : ℚ))
      (b := (-9512065319/50000000000 : ℚ)) (t := (14410231099101/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_08 :
    Real.log 2 * nodeT 30 * nodeT 8 ≤
      Real.binEntropy (nodeX 30 * nodeX 8 + nodeF 30 * nodeF 8) := by
  have hp : Real.log ((9899451/50000000 : ℚ) : ℝ) ≤ ((-1619543704367/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((40100549/50000000 : ℚ) : ℝ) ≤ ((-220632980433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/50000000 : ℚ)) (a := (-1619543704367/1000000000000 : ℚ))
      (b := (-220632980433/1000000000000 : ℚ)) (t := (15791321285577/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_09 :
    Real.log 2 * nodeT 30 * nodeT 9 ≤
      Real.binEntropy (nodeX 30 * nodeX 9 + nodeF 30 * nodeF 9) := by
  have hp : Real.log ((89095059/400000000 : ℚ) : ℝ) ≤ ((-1501760668711/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((310904941/400000000 : ℚ) : ℝ) ≤ ((-62994334399/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (89095059/400000000 : ℚ)) (a := (-1501760668711/1000000000000 : ℚ))
      (b := (-62994334399/250000000000 : ℚ)) (t := (33886794058731/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_10 :
    Real.log 2 * nodeT 30 * nodeT 10 ≤
      Real.binEntropy (nodeX 30 * nodeX 10 + nodeF 30 * nodeF 10) := by
  have hp : Real.log ((9899451/40000000 : ℚ) : ℝ) ≤ ((-1396400153053/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((30100549/40000000 : ℚ) : ℝ) ≤ ((-284336043319/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/40000000 : ℚ)) (a := (-1396400153053/1000000000000 : ℚ))
      (b := (-284336043319/1000000000000 : ℚ)) (t := (17999807847867/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_11 :
    Real.log 2 * nodeT 30 * nodeT 11 ≤
      Real.binEntropy (nodeX 30 * nodeX 11 + nodeF 30 * nodeF 11) := by
  have hp : Real.log ((108893961/400000000 : ℚ) : ℝ) ≤ ((-1301089973249/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((291106039/400000000 : ℚ) : ℝ) ≤ ((-3972211889/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (108893961/400000000 : ℚ)) (a := (-1301089973249/1000000000000 : ℚ))
      (b := (-3972211889/12500000000 : ℚ)) (t := (37936154324673/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_12 :
    Real.log 2 * nodeT 30 * nodeT 12 ≤
      Real.binEntropy (nodeX 30 * nodeX 12 + nodeF 30 * nodeF 12) := by
  have hp : Real.log ((29698353/100000000 : ℚ) : ℝ) ≤ ((-1214078596259/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70301647/100000000 : ℚ) : ℝ) ≤ ((-352374959277/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29698353/100000000 : ℚ)) (a := (-1214078596259/1000000000000 : ℚ))
      (b := (-352374959277/1000000000000 : ℚ)) (t := (39708532401723/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_13 :
    Real.log 2 * nodeT 30 * nodeT 13 ≤
      Real.binEntropy (nodeX 30 * nodeX 13 + nodeF 30 * nodeF 13) := by
  have hp : Real.log ((128692863/400000000 : ℚ) : ℝ) ≤ ((-567017944293/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((271307137/400000000 : ℚ) : ℝ) ≤ ((-194106510557/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (128692863/400000000 : ℚ)) (a := (-567017944293/500000000000 : ℚ))
      (b := (-194106510557/500000000000 : ℚ)) (t := (20663328923883/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_14 :
    Real.log 2 * nodeT 30 * nodeT 14 ≤
      Real.binEntropy (nodeX 30 * nodeX 14 + nodeF 30 * nodeF 14) := by
  have hp : Real.log ((69296157/200000000 : ℚ) : ℝ) ≤ ((-66245494777/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((130703843/200000000 : ℚ) : ℝ) ≤ ((-425383343133/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (69296157/200000000 : ℚ)) (a := (-66245494777/62500000000 : ℚ))
      (b := (-425383343133/1000000000000 : ℚ)) (t := (21399364471221/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_15 :
    Real.log 2 * nodeT 30 * nodeT 15 ≤
      Real.binEntropy (nodeX 30 * nodeX 15 + nodeF 30 * nodeF 15) := by
  have hp : Real.log ((29698353/80000000 : ℚ) : ℝ) ≤ ((-198187008989/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50301647/80000000 : ℚ) : ℝ) ≤ ((-231994407281/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29698353/80000000 : ℚ)) (a := (-198187008989/200000000000 : ℚ))
      (b := (-231994407281/500000000000 : ℚ)) (t := (44131584250719/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_16 :
    Real.log 2 * nodeT 30 * nodeT 16 ≤
      Real.binEntropy (nodeX 30 * nodeX 16 + nodeF 30 * nodeF 16) := by
  have hp : Real.log ((9899451/25000000 : ℚ) : ℝ) ≤ ((-926396523807/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15100549/25000000 : ℚ) : ℝ) ≤ ((-504144724089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/25000000 : ℚ)) (a := (-926396523807/1000000000000 : ℚ))
      (b := (-504144724089/1000000000000 : ℚ)) (t := (9066192513669/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_17 :
    Real.log 2 * nodeT 30 * nodeT 17 ≤
      Real.binEntropy (nodeX 30 * nodeX 17 + nodeF 30 * nodeF 17) := by
  have hp : Real.log ((168290667/400000000 : ℚ) : ℝ) ≤ ((-865771901991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((231709333/400000000 : ℚ) : ℝ) ≤ ((-272990417971/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (168290667/400000000 : ℚ)) (a := (-865771901991/1000000000000 : ℚ))
      (b := (-272990417971/500000000000 : ℚ)) (t := (46401707878839/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_18 :
    Real.log 2 * nodeT 30 * nodeT 18 ≤
      Real.binEntropy (nodeX 30 * nodeX 18 + nodeF 30 * nodeF 18) := by
  have hp : Real.log ((89095059/200000000 : ℚ) : ℝ) ≤ ((-808613488151/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((110904941/200000000 : ℚ) : ℝ) ≤ ((-589643919529/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (89095059/200000000 : ℚ)) (a := (-808613488151/1000000000000 : ℚ))
      (b := (-589643919529/1000000000000 : ℚ)) (t := (11836971082341/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_19 :
    Real.log 2 * nodeT 30 * nodeT 19 ≤
      Real.binEntropy (nodeX 30 * nodeX 19 + nodeF 30 * nodeF 19) := by
  have hp : Real.log ((188089569/400000000 : ℚ) : ℝ) ≤ ((-754546266881/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((211910431/400000000 : ℚ) : ℝ) ≤ ((-19853151781/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (188089569/400000000 : ℚ)) (a := (-754546266881/1000000000000 : ℚ))
      (b := (-19853151781/31250000000 : ℚ)) (t := (9634583240271/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_20 :
    Real.log 2 * nodeT 30 * nodeT 20 ≤
      Real.binEntropy (nodeX 30 * nodeX 20 + nodeF 30 * nodeF 20) := by
  have hp : Real.log ((9899451/20000000 : ℚ) : ℝ) ≤ ((-703252972493/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10100549/20000000 : ℚ) : ℝ) ≤ ((-136628498949/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9899451/20000000 : ℚ)) (a := (-703252972493/1000000000000 : ℚ))
      (b := (-136628498949/200000000000 : ℚ)) (t := (9775933578747/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_21 :
    Real.log 2 * nodeT 30 * nodeT 21 ≤
      Real.binEntropy (nodeX 30 * nodeX 21 + nodeF 30 * nodeF 21) := by
  have hp : Real.log ((200089569/400000000 : ℚ) : ℝ) ≤ ((-692699435809/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((199910431/400000000 : ℚ) : ℝ) ≤ ((-693595125869/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (200089569/400000000 : ℚ)) (a := (-692699435809/1000000000000 : ℚ))
      (b := (-693595125869/1000000000000 : ℚ)) (t := (24690103929207/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_22 :
    Real.log 2 * nodeT 30 * nodeT 22 ≤
      Real.binEntropy (nodeX 30 * nodeX 22 + nodeF 30 * nodeF 22) := by
  have hp : Real.log ((501274197/1000000000 : ℚ) : ℝ) ≤ ((-345301014103/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((498725803/1000000000 : ℚ) : ℝ) ≤ ((-17392470681/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (501274197/1000000000 : ℚ)) (a := (-345301014103/500000000000 : ℚ))
      (b := (-17392470681/25000000000 : ℚ)) (t := (24729645631617/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_23 :
    Real.log 2 * nodeT 30 * nodeT 23 ≤
      Real.binEntropy (nodeX 30 * nodeX 23 + nodeF 30 * nodeF 23) := by
  have hp : Real.log ((251687373/500000000 : ℚ) : ℝ) ≤ ((-686420364401/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((248312627/500000000 : ℚ) : ℝ) ≤ ((-43744972087/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (251687373/500000000 : ℚ)) (a := (-686420364401/1000000000000 : ℚ))
      (b := (-43744972087/62500000000 : ℚ)) (t := (6199714027053/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_24 :
    Real.log 2 * nodeT 30 * nodeT 24 ≤
      Real.binEntropy (nodeX 30 * nodeX 24 + nodeF 30 * nodeF 24) := by
  have hp : Real.log ((101095059/200000000 : ℚ) : ℝ) ≤ ((-170564028529/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((98904941/200000000 : ℚ) : ℝ) ≤ ((-704158169609/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (101095059/200000000 : ℚ)) (a := (-170564028529/250000000000 : ℚ))
      (b := (-704158169609/1000000000000 : ℚ)) (t := (49713053012847/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_25 :
    Real.log 2 * nodeT 30 * nodeT 25 ≤
      Real.binEntropy (nodeX 30 * nodeX 25 + nodeF 30 * nodeF 25) := by
  have hp : Real.log ((126893961/250000000 : ℚ) : ℝ) ≤ ((-678109132923/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123106039/250000000 : ℚ) : ℝ) ≤ ((-141682965639/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (126893961/250000000 : ℚ)) (a := (-678109132923/1000000000000 : ℚ))
      (b := (-141682965639/200000000000 : ℚ)) (t := (24901809504057/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_26 :
    Real.log 2 * nodeT 30 * nodeT 26 ≤
      Real.binEntropy (nodeX 30 * nodeX 26 + nodeF 30 * nodeF 26) := by
  have hp : Real.log ((509676393/1000000000 : ℚ) : ℝ) ≤ ((-134795855637/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((490323607/1000000000 : ℚ) : ℝ) ≤ ((-44543105213/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (509676393/1000000000 : ℚ)) (a := (-134795855637/200000000000 : ℚ))
      (b := (-44543105213/62500000000 : ℚ)) (t := (24937552003707/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_27 :
    Real.log 2 * nodeT 30 * nodeT 27 ≤
      Real.binEntropy (nodeX 30 * nodeX 27 + nodeF 30 * nodeF 27) := by
  have hp : Real.log ((204290667/400000000 : ℚ) : ℝ) ≤ ((-83990091143/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195709333/400000000 : ℚ) : ℝ) ≤ ((-714833983497/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (204290667/400000000 : ℚ)) (a := (-83990091143/125000000000 : ℚ))
      (b := (-714833983497/1000000000000 : ℚ)) (t := (49904527833/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_28 :
    Real.log 2 * nodeT 30 * nodeT 28 ≤
      Real.binEntropy (nodeX 30 * nodeX 28 + nodeF 30 * nodeF 28) := by
  have hp : Real.log ((255888471/500000000 : ℚ) : ℝ) ≤ ((-669866409023/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((244111529/500000000 : ℚ) : ℝ) ≤ ((-179245722873/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (255888471/500000000 : ℚ)) (a := (-669866409023/1000000000000 : ℚ))
      (b := (-179245722873/250000000000 : ℚ)) (t := (24963966460791/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_29 :
    Real.log 2 * nodeT 30 * nodeT 29 ≤
      Real.binEntropy (nodeX 30 * nodeX 29 + nodeF 30 * nodeF 29) := by
  have hp : Real.log ((513877491/1000000000 : ℚ) : ℝ) ≤ ((-66577038629/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((486122509/1000000000 : ℚ) : ℝ) ≤ ((-90161826339/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (513877491/1000000000 : ℚ)) (a := (-66577038629/100000000000 : ℚ))
      (b := (-90161826339/125000000000 : ℚ)) (t := (4996416531843/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_30_30 :
    Real.log 2 * nodeT 30 * nodeT 30 ≤
      Real.binEntropy (nodeX 30 * nodeX 30 + nodeF 30 * nodeF 30) := by
  have hp : Real.log ((51205718101401/100000000000000 : ℚ) : ℝ) ≤ ((-669318978507/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48794281898599/100000000000000 : ℚ) : ℝ) ≤ ((-3587785271/5000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51205718101401/100000000000000 : ℚ)) (a := (-669318978507/1000000000000 : ℚ))
      (b := (-3587785271/5000000000 : ℚ)) (t := (24989511100401/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_30 (j : ℕ) (hj : j ≤ 30) :
    Real.log 2 * nodeT 30 * nodeT j ≤
      Real.binEntropy (nodeX 30 * nodeX j + nodeF 30 * nodeF j) := by
  interval_cases j
  · exact pair_30_00
  · exact pair_30_01
  · exact pair_30_02
  · exact pair_30_03
  · exact pair_30_04
  · exact pair_30_05
  · exact pair_30_06
  · exact pair_30_07
  · exact pair_30_08
  · exact pair_30_09
  · exact pair_30_10
  · exact pair_30_11
  · exact pair_30_12
  · exact pair_30_13
  · exact pair_30_14
  · exact pair_30_15
  · exact pair_30_16
  · exact pair_30_17
  · exact pair_30_18
  · exact pair_30_19
  · exact pair_30_20
  · exact pair_30_21
  · exact pair_30_22
  · exact pair_30_23
  · exact pair_30_24
  · exact pair_30_25
  · exact pair_30_26
  · exact pair_30_27
  · exact pair_30_28
  · exact pair_30_29
  · exact pair_30_30

end Frankl.Certificate
