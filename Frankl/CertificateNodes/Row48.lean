import Frankl.CertificateNodes.Row46

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_48_00 :
    Real.log 2 * nodeT 48 * nodeT 0 ≤
      Real.binEntropy (nodeX 48 * nodeX 0 + nodeF 48 * nodeF 0) := by
  have h : 0 ≤ nodeX 48 * nodeX 0 + nodeF 48 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 48 * nodeX 0 + nodeF 48 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_48_01 :
    Real.log 2 * nodeT 48 * nodeT 1 ≤
      Real.binEntropy (nodeX 48 * nodeX 1 + nodeF 48 * nodeF 1) := by
  have hp : Real.log ((4030381/200000000 : ℚ) : ℝ) ≤ ((-122014264191/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195969619/200000000 : ℚ) : ℝ) ≤ ((-20357724431/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/200000000 : ℚ)) (a := (-122014264191/31250000000 : ℚ))
      (b := (-20357724431/1000000000000 : ℚ)) (t := (58489872639/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_02 :
    Real.log 2 * nodeT 48 * nodeT 2 ≤
      Real.binEntropy (nodeX 48 * nodeX 2 + nodeF 48 * nodeF 2) := by
  have hp : Real.log ((4030381/100000000 : ℚ) : ℝ) ≤ ((-200706829597/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95969619/100000000 : ℚ) : ℝ) ≤ ((-20569256677/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/100000000 : ℚ)) (a := (-200706829597/62500000000 : ℚ))
      (b := (-20569256677/500000000000 : ℚ)) (t := (33089737659/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_03 :
    Real.log 2 * nodeT 48 * nodeT 3 ≤
      Real.binEntropy (nodeX 48 * nodeX 3 + nodeF 48 * nodeF 3) := by
  have hp : Real.log ((12091143/200000000 : ℚ) : ℝ) ≤ ((-701461041361/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((187908857/200000000 : ℚ) : ℝ) ≤ ((-62360324461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12091143/200000000 : ℚ)) (a := (-701461041361/250000000000 : ℚ))
      (b := (-62360324461/1000000000000 : ℚ)) (t := (592826827989/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_04 :
    Real.log 2 * nodeT 48 * nodeT 4 ≤
      Real.binEntropy (nodeX 48 * nodeX 4 + nodeF 48 * nodeF 4) := by
  have hp : Real.log ((4030381/50000000 : ℚ) : ℝ) ≤ ((-39346282703/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45969619/50000000 : ℚ) : ℝ) ≤ ((-16808456731/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/50000000 : ℚ)) (a := (-39346282703/15625000000 : ℚ))
      (b := (-16808456731/200000000000 : ℚ)) (t := (3737335713639/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_05 :
    Real.log 2 * nodeT 48 * nodeT 5 ≤
      Real.binEntropy (nodeX 48 * nodeX 5 + nodeF 48 * nodeF 5) := by
  have hp : Real.log ((4030381/40000000 : ℚ) : ℝ) ≤ ((-1147509270839/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35969619/40000000 : ℚ) : ℝ) ≤ ((-106204788619/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/40000000 : ℚ)) (a := (-1147509270839/500000000000 : ℚ))
      (b := (-106204788619/1000000000000 : ℚ)) (t := (556384193013/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_06 :
    Real.log 2 * nodeT 48 * nodeT 6 ≤
      Real.binEntropy (nodeX 48 * nodeX 6 + nodeF 48 * nodeF 6) := by
  have hp : Real.log ((12091143/100000000 : ℚ) : ℝ) ≤ ((-528174246221/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((87908857/100000000 : ℚ) : ℝ) ≤ ((-6443481207/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12091143/100000000 : ℚ)) (a := (-528174246221/250000000000 : ℚ))
      (b := (-6443481207/50000000000 : ℚ)) (t := (2556674635053/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_07 :
    Real.log 2 * nodeT 48 * nodeT 7 ≤
      Real.binEntropy (nodeX 48 * nodeX 7 + nodeF 48 * nodeF 7) := by
  have hp : Real.log ((28212667/200000000 : ℚ) : ℝ) ≤ ((-61204572033/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((171787333/200000000 : ℚ) : ℝ) ≤ ((-30412018159/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28212667/200000000 : ℚ)) (a := (-61204572033/31250000000 : ℚ))
      (b := (-30412018159/200000000000 : ℚ)) (t := (5729242918641/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_08 :
    Real.log 2 * nodeT 48 * nodeT 8 ≤
      Real.binEntropy (nodeX 48 * nodeX 8 + nodeF 48 * nodeF 8) := by
  have hp : Real.log ((4030381/25000000 : ℚ) : ℝ) ≤ ((-114063432027/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20969619/25000000 : ℚ) : ℝ) ≤ ((-175801148929/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/25000000 : ℚ)) (a := (-114063432027/62500000000 : ℚ))
      (b := (-175801148929/1000000000000 : ℚ)) (t := (6278338982157/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_09 :
    Real.log 2 * nodeT 48 * nodeT 9 ≤
      Real.binEntropy (nodeX 48 * nodeX 9 + nodeF 48 * nodeF 9) := by
  have hp : Real.log ((36273429/200000000 : ℚ) : ℝ) ≤ ((-213403984597/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((163726571/200000000 : ℚ) : ℝ) ≤ ((-6253736879/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (36273429/200000000 : ℚ)) (a := (-213403984597/125000000000 : ℚ))
      (b := (-6253736879/31250000000 : ℚ)) (t := (13472766228471/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_10 :
    Real.log 2 * nodeT 48 * nodeT 10 ≤
      Real.binEntropy (nodeX 48 * nodeX 10 + nodeF 48 * nodeF 10) := by
  have hp : Real.log ((4030381/20000000 : ℚ) : ℝ) ≤ ((-800935680559/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15969619/20000000 : ℚ) : ℝ) ≤ ((-5626104221/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/20000000 : ℚ)) (a := (-800935680559/500000000000 : ℚ))
      (b := (-5626104221/25000000000 : ℚ)) (t := (7156392631047/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_11 :
    Real.log 2 * nodeT 48 * nodeT 11 ≤
      Real.binEntropy (nodeX 48 * nodeX 11 + nodeF 48 * nodeF 11) := by
  have hp : Real.log ((44334191/200000000 : ℚ) : ℝ) ≤ ((-1506561181313/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((155665809/200000000 : ℚ) : ℝ) ≤ ((-50121181439/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (44334191/200000000 : ℚ)) (a := (-1506561181313/1000000000000 : ℚ))
      (b := (-50121181439/200000000000 : ℚ)) (t := (15082717413093/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_12 :
    Real.log 2 * nodeT 48 * nodeT 12 ≤
      Real.binEntropy (nodeX 48 * nodeX 12 + nodeF 48 * nodeF 12) := by
  have hp : Real.log ((12091143/50000000 : ℚ) : ℝ) ≤ ((-354887451081/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37908857/50000000 : ℚ) : ℝ) ≤ ((-276838226707/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12091143/50000000 : ℚ)) (a := (-354887451081/250000000000 : ℚ))
      (b := (-276838226707/1000000000000 : ℚ)) (t := (15787382347143/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_13 :
    Real.log 2 * nodeT 48 * nodeT 13 ≤
      Real.binEntropy (nodeX 48 * nodeX 13 + nodeF 48 * nodeF 13) := by
  have hp : Real.log ((52394953/200000000 : ℚ) : ℝ) ≤ ((-26790141933/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((147605047/200000000 : ℚ) : ℝ) ≤ ((-75944315299/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (52394953/200000000 : ℚ)) (a := (-26790141933/20000000000 : ℚ))
      (b := (-75944315299/250000000000 : ℚ)) (t := (8215359635703/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_14 :
    Real.log 2 * nodeT 48 * nodeT 14 ≤
      Real.binEntropy (nodeX 48 * nodeX 14 + nodeF 48 * nodeF 14) := by
  have hp : Real.log ((28212667/100000000 : ℚ) : ℝ) ≤ ((-79087445281/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71787333/100000000 : ℚ) : ℝ) ≤ ((-331462146107/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28212667/100000000 : ℚ)) (a := (-79087445281/62500000000 : ℚ))
      (b := (-331462146107/1000000000000 : ℚ)) (t := (8507993835561/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_15 :
    Real.log 2 * nodeT 48 * nodeT 15 ≤
      Real.binEntropy (nodeX 48 * nodeX 15 + nodeF 48 * nodeF 15) := by
  have hp : Real.log ((12091143/40000000 : ℚ) : ℝ) ≤ ((-119640625301/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27908857/40000000 : ℚ) : ℝ) ≤ ((-22495960029/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12091143/40000000 : ℚ)) (a := (-119640625301/100000000000 : ℚ))
      (b := (-22495960029/62500000000 : ℚ)) (t := (17545906433979/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_16 :
    Real.log 2 * nodeT 48 * nodeT 16 ≤
      Real.binEntropy (nodeX 48 * nodeX 16 + nodeF 48 * nodeF 16) := by
  have hp : Real.log ((4030381/12500000 : ℚ) : ℝ) ≤ ((-35370866621/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8469619/12500000 : ℚ) : ℝ) ≤ ((-389243118943/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/12500000 : ℚ)) (a := (-35370866621/31250000000 : ℚ))
      (b := (-389243118943/1000000000000 : ℚ)) (t := (3604551439929/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_17 :
    Real.log 2 * nodeT 48 * nodeT 17 ≤
      Real.binEntropy (nodeX 48 * nodeX 17 + nodeF 48 * nodeF 17) := by
  have hp : Real.log ((68516477/200000000 : ℚ) : ℝ) ≤ ((-133905388757/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((131483523/200000000 : ℚ) : ℝ) ≤ ((-209717911579/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (68516477/200000000 : ℚ)) (a := (-133905388757/125000000000 : ℚ))
      (b := (-209717911579/500000000000 : ℚ)) (t := (18448465846899/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_18 :
    Real.log 2 * nodeT 48 * nodeT 18 ≤
      Real.binEntropy (nodeX 48 * nodeX 18 + nodeF 48 * nodeF 18) := by
  have hp : Real.log ((36273429/100000000 : ℚ) : ℝ) ≤ ((-126760587027/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63726571/100000000 : ℚ) : ℝ) ≤ ((-450568583221/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (36273429/100000000 : ℚ)) (a := (-126760587027/125000000000 : ℚ))
      (b := (-450568583221/1000000000000 : ℚ)) (t := (4706162051481/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_19 :
    Real.log 2 * nodeT 48 * nodeT 19 ≤
      Real.binEntropy (nodeX 48 * nodeX 19 + nodeF 48 * nodeF 19) := by
  have hp : Real.log ((76577239/200000000 : ℚ) : ℝ) ≤ ((-192003494989/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123422761/200000000 : ℚ) : ℝ) ≤ ((-96540364627/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76577239/200000000 : ℚ)) (a := (-192003494989/200000000000 : ℚ))
      (b := (-96540364627/200000000000 : ℚ)) (t := (3830533141611/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_20 :
    Real.log 2 * nodeT 48 * nodeT 20 ≤
      Real.binEntropy (nodeX 48 * nodeX 20 + nodeF 48 * nodeF 20) := by
  have hp : Real.log ((4030381/10000000 : ℚ) : ℝ) ≤ ((-454362090279/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5969619/10000000 : ℚ) : ℝ) ≤ ((-257950993359/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4030381/10000000 : ℚ)) (a := (-454362090279/500000000000 : ℚ))
      (b := (-257950993359/500000000000 : ℚ)) (t := (3886731437127/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_21 :
    Real.log 2 * nodeT 48 * nodeT 21 ≤
      Real.binEntropy (nodeX 48 * nodeX 21 + nodeF 48 * nodeF 21) := by
  have hp : Real.log ((84077239/200000000 : ℚ) : ℝ) ≤ ((-866581478289/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((115922761/200000000 : ℚ) : ℝ) ≤ ((-109078650133/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (84077239/200000000 : ℚ)) (a := (-866581478289/1000000000000 : ℚ))
      (b := (-109078650133/200000000000 : ℚ)) (t := (9816331335987/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_22 :
    Real.log 2 * nodeT 48 * nodeT 22 ≤
      Real.binEntropy (nodeX 48 * nodeX 22 + nodeF 48 * nodeF 22) := by
  have hp : Real.log ((211927907/500000000 : ℚ) : ℝ) ≤ ((-858361942901/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((288072093/500000000 : ℚ) : ℝ) ≤ ((-137849331673/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (211927907/500000000 : ℚ)) (a := (-858361942901/1000000000000 : ℚ))
      (b := (-137849331673/250000000000 : ℚ)) (t := (9832052389797/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_23 :
    Real.log 2 * nodeT 48 * nodeT 23 ≤
      Real.binEntropy (nodeX 48 * nodeX 23 + nodeF 48 * nodeF 23) := by
  have hp : Real.log ((107698763/250000000 : ℚ) : ℝ) ≤ ((-842122819371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((142301237/250000000 : ℚ) : ℝ) ≤ ((-281757359949/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (107698763/250000000 : ℚ)) (a := (-842122819371/1000000000000 : ℚ))
      (b := (-281757359949/500000000000 : ℚ)) (t := (2464892300673/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_24 :
    Real.log 2 * nodeT 48 * nodeT 24 ≤
      Real.binEntropy (nodeX 48 * nodeX 24 + nodeF 48 * nodeF 24) := by
  have hp : Real.log ((43773429/100000000 : ℚ) : ℝ) ≤ ((-826143196521/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((56226571/100000000 : ℚ) : ℝ) ≤ ((-287890373611/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (43773429/100000000 : ℚ)) (a := (-826143196521/1000000000000 : ℚ))
      (b := (-287890373611/500000000000 : ℚ)) (t := (19764995785227/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_25 :
    Real.log 2 * nodeT 48 * nodeT 25 ≤
      Real.binEntropy (nodeX 48 * nodeX 25 + nodeF 48 * nodeF 25) := by
  have hp : Real.log ((55584191/125000000 : ℚ) : ℝ) ≤ ((-162082982201/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((69415809/125000000 : ℚ) : ℝ) ≤ ((-294099550169/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (55584191/125000000 : ℚ)) (a := (-162082982201/200000000000 : ℚ))
      (b := (-294099550169/500000000000 : ℚ)) (t := (9900501579837/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_26 :
    Real.log 2 * nodeT 48 * nodeT 26 ≤
      Real.binEntropy (nodeX 48 * nodeX 26 + nodeF 48 * nodeF 26) := by
  have hp : Real.log ((225806383/500000000 : ℚ) : ℝ) ≤ ((-198732544681/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((274193617/500000000 : ℚ) : ℝ) ≤ ((-60077361019/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (225806383/500000000 : ℚ)) (a := (-198732544681/250000000000 : ℚ))
      (b := (-60077361019/100000000000 : ℚ)) (t := (9914712140487/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_27 :
    Real.log 2 * nodeT 48 * nodeT 27 ≤
      Real.binEntropy (nodeX 48 * nodeX 27 + nodeF 48 * nodeF 27) := by
  have hp : Real.log ((91016477/200000000 : ℚ) : ℝ) ≤ ((-196819202621/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((108983523/200000000 : ℚ) : ℝ) ≤ ((-7589008261/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91016477/200000000 : ℚ)) (a := (-196819202621/250000000000 : ℚ))
      (b := (-7589008261/12500000000 : ℚ)) (t := (19841122653/20000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_28 :
    Real.log 2 * nodeT 48 * nodeT 28 ≤
      Real.binEntropy (nodeX 48 * nodeX 28 + nodeF 48 * nodeF 28) := by
  have hp : Real.log ((114638001/250000000 : ℚ) : ℝ) ≤ ((-389840785843/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((135361999/250000000 : ℚ) : ℝ) ≤ ((-153377063521/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (114638001/250000000 : ℚ)) (a := (-389840785843/500000000000 : ℚ))
      (b := (-153377063521/250000000000 : ℚ)) (t := (9925214042931/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_29 :
    Real.log 2 * nodeT 48 * nodeT 29 ≤
      Real.binEntropy (nodeX 48 * nodeX 29 + nodeF 48 * nodeF 29) := by
  have hp : Real.log ((232745621/500000000 : ℚ) : ℝ) ≤ ((-764661996617/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((267254379/500000000 : ℚ) : ℝ) ≤ ((-626407163241/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (232745621/500000000 : ℚ)) (a := (-764661996617/1000000000000 : ℚ))
      (b := (-626407163241/1000000000000 : ℚ)) (t := (1986483342063/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_30 :
    Real.log 2 * nodeT 48 * nodeT 30 ≤
      Real.binEntropy (nodeX 48 * nodeX 30 + nodeF 48 * nodeF 30) := by
  have hp : Real.log ((23593331970831/50000000000000 : ℚ) : ℝ) ≤ ((-30042355077/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26406668029169/50000000000000 : ℚ) : ℝ) ≤ ((-319203225151/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23593331970831/50000000000000 : ℚ)) (a := (-30042355077/40000000000 : ℚ))
      (b := (-319203225151/500000000000 : ℚ)) (t := (9935370121941/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_31 :
    Real.log 2 * nodeT 48 * nodeT 31 ≤
      Real.binEntropy (nodeX 48 * nodeX 31 + nodeF 48 * nodeF 31) := by
  have hp : Real.log ((23905924767851/50000000000000 : ℚ) : ℝ) ≤ ((-184474169743/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26094075232149/50000000000000 : ℚ) : ℝ) ≤ ((-130062943893/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23905924767851/50000000000000 : ℚ)) (a := (-184474169743/250000000000 : ℚ))
      (b := (-130062943893/200000000000 : ℚ)) (t := (155260809429/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_32 :
    Real.log 2 * nodeT 48 * nodeT 32 ≤
      Real.binEntropy (nodeX 48 * nodeX 32 + nodeF 48 * nodeF 32) := by
  have hp : Real.log ((6054629461313/12500000000000 : ℚ) : ℝ) ≤ ((-724905464661/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6445370538687/12500000000000 : ℚ) : ℝ) ≤ ((-33118325857/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6054629461313/12500000000000 : ℚ)) (a := (-724905464661/1000000000000 : ℚ))
      (b := (-33118325857/50000000000 : ℚ)) (t := (99372562509/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_33 :
    Real.log 2 * nodeT 48 * nodeT 33 ≤
      Real.binEntropy (nodeX 48 * nodeX 33 + nodeF 48 * nodeF 33) := by
  have hp : Real.log ((24374814524143/50000000000000 : ℚ) : ℝ) ≤ ((-179618149459/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25625185475857/50000000000000 : ℚ) : ℝ) ≤ ((-66844732991/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24374814524143/50000000000000 : ℚ)) (a := (-179618149459/250000000000 : ℚ))
      (b := (-66844732991/100000000000 : ℚ)) (t := (9937373512869/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_34 :
    Real.log 2 * nodeT 48 * nodeT 34 ≤
      Real.binEntropy (nodeX 48 * nodeX 34 + nodeF 48 * nodeF 34) := by
  have hp : Real.log ((24531110922653/50000000000000 : ℚ) : ℝ) ≤ ((-712080859853/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25468889077347/50000000000000 : ℚ) : ℝ) ≤ ((-674565334293/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24531110922653/50000000000000 : ℚ)) (a := (-712080859853/1000000000000 : ℚ))
      (b := (-674565334293/1000000000000 : ℚ)) (t := (9937429162617/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_35 :
    Real.log 2 * nodeT 48 * nodeT 35 ≤
      Real.binEntropy (nodeX 48 * nodeX 35 + nodeF 48 * nodeF 35) := by
  have hp : Real.log ((12421852000027/25000000000000 : ℚ) : ℝ) ≤ ((-349709322571/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12578147999973/25000000000000 : ℚ) : ℝ) ≤ ((-343457401119/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12421852000027/25000000000000 : ℚ)) (a := (-349709322571/500000000000 : ℚ))
      (b := (-343457401119/500000000000 : ℚ)) (t := (19874908012509/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_36 :
    Real.log 2 * nodeT 48 * nodeT 36 ≤
      Real.binEntropy (nodeX 48 * nodeX 36 + nodeF 48 * nodeF 36) := by
  have hp : Real.log ((12578148398537/25000000000000 : ℚ) : ℝ) ≤ ((-686914770551/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12421851601463/25000000000000 : ℚ) : ℝ) ≤ ((-174854669307/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12578148398537/25000000000000 : ℚ)) (a := (-686914770551/1000000000000 : ℚ))
      (b := (-174854669307/250000000000 : ℚ)) (t := (19874908012509/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_37 :
    Real.log 2 * nodeT 48 * nodeT 37 ≤
      Real.binEntropy (nodeX 48 * nodeX 37 + nodeF 48 * nodeF 37) := by
  have hp : Real.log ((1018755594979/2000000000000 : ℚ) : ℝ) ≤ ((-134913060599/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((981244405021/2000000000000 : ℚ) : ℝ) ≤ ((-178020223087/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1018755594979/2000000000000 : ℚ)) (a := (-134913060599/200000000000 : ℚ))
      (b := (-178020223087/250000000000 : ℚ)) (t := (9937429162617/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_38 :
    Real.log 2 * nodeT 48 * nodeT 38 ≤
      Real.binEntropy (nodeX 48 * nodeX 38 + nodeF 48 * nodeF 38) := by
  have hp : Real.log ((6445370737969/12500000000000 : ℚ) : ℝ) ≤ ((-662366486221/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6054629262031/12500000000000 : ℚ) : ℝ) ≤ ((-28996219903/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6445370737969/12500000000000 : ℚ)) (a := (-662366486221/1000000000000 : ℚ))
      (b := (-28996219903/40000000000 : ℚ)) (t := (99372562509/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_39 :
    Real.log 2 * nodeT 48 * nodeT 39 ≤
      Real.binEntropy (nodeX 48 * nodeX 39 + nodeF 48 * nodeF 39) := by
  have hp : Real.log ((12968889675193/25000000000000 : ℚ) : ℝ) ≤ ((-164080609339/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12031110324807/25000000000000 : ℚ) : ℝ) ≤ ((-731380002811/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12968889675193/25000000000000 : ℚ)) (a := (-164080609339/250000000000 : ℚ))
      (b := (-731380002811/1000000000000 : ℚ)) (t := (3974817038247/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_40 :
    Real.log 2 * nodeT 48 * nodeT 40 ≤
      Real.binEntropy (nodeX 48 * nodeX 40 + nodeF 48 * nodeF 40) := by
  have hp : Real.log ((26094076029277/50000000000000 : ℚ) : ℝ) ≤ ((-162578672229/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23905923970723/50000000000000 : ℚ) : ℝ) ≤ ((-737896712317/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26094076029277/50000000000000 : ℚ)) (a := (-162578672229/250000000000 : ℚ))
      (b := (-737896712317/1000000000000 : ℚ)) (t := (155260809429/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_41 :
    Real.log 2 * nodeT 48 * nodeT 41 ≤
      Real.binEntropy (nodeX 48 * nodeX 41 + nodeF 48 * nodeF 41) := by
  have hp : Real.log ((26406668826297/50000000000000 : ℚ) : ℝ) ≤ ((-127681284023/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23593331173703/50000000000000 : ℚ) : ℝ) ≤ ((-751058910711/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26406668826297/50000000000000 : ℚ)) (a := (-127681284023/200000000000 : ℚ))
      (b := (-751058910711/1000000000000 : ℚ)) (t := (9935370121941/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_42 :
    Real.log 2 * nodeT 48 * nodeT 42 ≤
      Real.binEntropy (nodeX 48 * nodeX 42 + nodeF 48 * nodeF 42) := by
  have hp : Real.log ((13359630951849/25000000000000 : ℚ) : ℝ) ≤ ((-313319140251/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11640369048151/25000000000000 : ℚ) : ℝ) ≤ ((-95549584737/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13359630951849/25000000000000 : ℚ)) (a := (-313319140251/500000000000 : ℚ))
      (b := (-95549584737/125000000000 : ℚ)) (t := (19865602579647/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_43 :
    Real.log 2 * nodeT 48 * nodeT 43 ≤
      Real.binEntropy (nodeX 48 * nodeX 43 + nodeF 48 * nodeF 43) := by
  have hp : Real.log ((27031854981099/50000000000000 : ℚ) : ℝ) ≤ ((-615007020739/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22968145018901/50000000000000 : ℚ) : ℝ) ≤ ((-3038729487/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27031854981099/50000000000000 : ℚ)) (a := (-615007020739/1000000000000 : ℚ))
      (b := (-3038729487/3906250000 : ℚ)) (t := (9928374153621/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_44 :
    Real.log 2 * nodeT 48 * nodeT 44 ≤
      Real.binEntropy (nodeX 48 * nodeX 44 + nodeF 48 * nodeF 44) := by
  have hp : Real.log ((54688896117/100000000000 : ℚ) : ℝ) ≤ ((-150877373299/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45311103883/100000000000 : ℚ) : ℝ) ≤ ((-395809032351/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (54688896117/100000000000 : ℚ)) (a := (-150877373299/250000000000 : ℚ))
      (b := (-395809032351/500000000000 : ℚ)) (t := (19842694758381/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_45 :
    Real.log 2 * nodeT 48 * nodeT 45 ≤
      Real.binEntropy (nodeX 48 * nodeX 45 + nodeF 48 * nodeF 45) := by
  have hp : Real.log ((2750074445701/5000000000000 : ℚ) : ℝ) ≤ ((-119561985991/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2249925554299/5000000000000 : ℚ) : ℝ) ≤ ((-39927039187/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2750074445701/5000000000000 : ℚ)) (a := (-119561985991/200000000000 : ℚ))
      (b := (-39927039187/50000000000 : ℚ)) (t := (154946785851/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_46 :
    Real.log 2 * nodeT 48 * nodeT 46 ≤
      Real.binEntropy (nodeX 48 * nodeX 46 + nodeF 48 * nodeF 46) := by
  have hp : Real.log ((172856505347/312500000000 : ℚ) : ℝ) ≤ ((-592142667719/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((139643494653/312500000000 : ℚ) : ℝ) ≤ ((-805511761089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (172856505347/312500000000 : ℚ)) (a := (-592142667719/1000000000000 : ℚ))
      (b := (-805511761089/1000000000000 : ℚ)) (t := (1238856802557/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_47 :
    Real.log 2 * nodeT 48 * nodeT 47 ≤
      Real.binEntropy (nodeX 48 * nodeX 47 + nodeF 48 * nodeF 47) := by
  have hp : Real.log ((27969633932921/50000000000000 : ℚ) : ℝ) ≤ ((-580903586143/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22030366067079/50000000000000 : ℚ) : ℝ) ≤ ((-163920245599/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27969633932921/50000000000000 : ℚ)) (a := (-580903586143/1000000000000 : ℚ))
      (b := (-163920245599/200000000000 : ℚ)) (t := (4947944306613/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_48_48 :
    Real.log 2 * nodeT 48 * nodeT 48 ≤
      Real.binEntropy (nodeX 48 * nodeX 48 + nodeF 48 * nodeF 48) := by
  have hp : Real.log ((14141113505161/25000000000000 : ℚ) : ℝ) ≤ ((-5697894189/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10858886494839/25000000000000 : ℚ) : ℝ) ≤ ((-833892048319/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14141113505161/25000000000000 : ℚ)) (a := (-5697894189/10000000000 : ℚ))
      (b := (-833892048319/1000000000000 : ℚ)) (t := (3950120475081/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_48 (j : ℕ) (hj : j ≤ 48) :
    Real.log 2 * nodeT 48 * nodeT j ≤
      Real.binEntropy (nodeX 48 * nodeX j + nodeF 48 * nodeF j) := by
  interval_cases j
  · exact pair_48_00
  · exact pair_48_01
  · exact pair_48_02
  · exact pair_48_03
  · exact pair_48_04
  · exact pair_48_05
  · exact pair_48_06
  · exact pair_48_07
  · exact pair_48_08
  · exact pair_48_09
  · exact pair_48_10
  · exact pair_48_11
  · exact pair_48_12
  · exact pair_48_13
  · exact pair_48_14
  · exact pair_48_15
  · exact pair_48_16
  · exact pair_48_17
  · exact pair_48_18
  · exact pair_48_19
  · exact pair_48_20
  · exact pair_48_21
  · exact pair_48_22
  · exact pair_48_23
  · exact pair_48_24
  · exact pair_48_25
  · exact pair_48_26
  · exact pair_48_27
  · exact pair_48_28
  · exact pair_48_29
  · exact pair_48_30
  · exact pair_48_31
  · exact pair_48_32
  · exact pair_48_33
  · exact pair_48_34
  · exact pair_48_35
  · exact pair_48_36
  · exact pair_48_37
  · exact pair_48_38
  · exact pair_48_39
  · exact pair_48_40
  · exact pair_48_41
  · exact pair_48_42
  · exact pair_48_43
  · exact pair_48_44
  · exact pair_48_45
  · exact pair_48_46
  · exact pair_48_47
  · exact pair_48_48

end Frankl.Certificate
