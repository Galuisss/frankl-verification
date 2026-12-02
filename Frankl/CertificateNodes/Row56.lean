import Frankl.CertificateNodes.Row54

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_56_00 :
    Real.log 2 * nodeT 56 * nodeT 0 ≤
      Real.binEntropy (nodeX 56 * nodeX 0 + nodeF 56 * nodeF 0) := by
  have h : 0 ≤ nodeX 56 * nodeX 0 + nodeF 56 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 56 * nodeX 0 + nodeF 56 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_56_01 :
    Real.log 2 * nodeT 56 * nodeT 1 ≤
      Real.binEntropy (nodeX 56 * nodeX 1 + nodeF 56 * nodeF 1) := by
  have hp : Real.log ((19/800 : ℚ) : ℝ) ≤ ((-1870086374249/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((781/800 : ℚ) : ℝ) ≤ ((-961463113/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/800 : ℚ)) (a := (-1870086374249/500000000000 : ℚ))
      (b := (-961463113/40000000000 : ℚ)) (t := (199818407363/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_02 :
    Real.log 2 * nodeT 56 * nodeT 2 ≤
      Real.binEntropy (nodeX 56 * nodeX 2 + nodeF 56 * nodeF 2) := by
  have hp : Real.log ((19/400 : ℚ) : ℝ) ≤ ((-1523512783969/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((381/400 : ℚ) : ℝ) ≤ ((-24332585989/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/400 : ℚ)) (a := (-1523512783969/500000000000 : ℚ))
      (b := (-24332585989/500000000000 : ℚ)) (t := (113044162703/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_03 :
    Real.log 2 * nodeT 56 * nodeT 3 ≤
      Real.binEntropy (nodeX 56 * nodeX 3 + nodeF 56 * nodeF 3) := by
  have hp : Real.log ((57/800 : ℚ) : ℝ) ≤ ((-264156045983/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((743/800 : ℚ) : ℝ) ≤ ((-73915682947/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/800 : ℚ)) (a := (-264156045983/100000000000 : ℚ))
      (b := (-73915682947/1000000000000 : ℚ)) (t := (2025268773313/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_04 :
    Real.log 2 * nodeT 56 * nodeT 4 ≤
      Real.binEntropy (nodeX 56 * nodeX 4 + nodeF 56 * nodeF 4) := by
  have hp : Real.log ((19/200 : ℚ) : ℝ) ≤ ((-1176939193689/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((181/200 : ℚ) : ℝ) ≤ ((-99820335279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/200 : ℚ)) (a := (-1176939193689/500000000000 : ℚ))
      (b := (-99820335279/1000000000000 : ℚ)) (t := (12767825204363/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_05 :
    Real.log 2 * nodeT 56 * nodeT 5 ≤
      Real.binEntropy (nodeX 56 * nodeX 5 + nodeF 56 * nodeF 5) := by
  have hp : Real.log ((19/160 : ℚ) : ℝ) ≤ ((-66585463627/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((141/160 : ℚ) : ℝ) ≤ ((-31603481213/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/160 : ℚ)) (a := (-66585463627/31250000000 : ℚ))
      (b := (-31603481213/250000000000 : ℚ)) (t := (1900770138721/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_06 :
    Real.log 2 * nodeT 56 * nodeT 6 ≤
      Real.binEntropy (nodeX 56 * nodeX 6 + nodeF 56 * nodeF 6) := by
  have hp : Real.log ((57/400 : ℚ) : ℝ) ≤ ((-194841327927/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((343/400 : ℚ) : ℝ) ≤ ((-153734099939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/400 : ℚ)) (a := (-194841327927/100000000000 : ℚ))
      (b := (-153734099939/1000000000000 : ℚ)) (t := (8734343753401/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_07 :
    Real.log 2 * nodeT 56 * nodeT 7 ≤
      Real.binEntropy (nodeX 56 * nodeX 7 + nodeF 56 * nodeF 7) := by
  have hp : Real.log ((133/800 : ℚ) : ℝ) ≤ ((-1794262599443/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((667/800 : ℚ) : ℝ) ≤ ((-181821681749/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/800 : ℚ)) (a := (-1794262599443/1000000000000 : ℚ))
      (b := (-181821681749/1000000000000 : ℚ)) (t := (19572759244397/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_08 :
    Real.log 2 * nodeT 56 * nodeT 8 ≤
      Real.binEntropy (nodeX 56 * nodeX 8 + nodeF 56 * nodeF 8) := by
  have hp : Real.log ((19/100 : ℚ) : ℝ) ≤ ((-830365603409/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((81/100 : ℚ) : ℝ) ≤ ((-13170064457/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/100 : ℚ)) (a := (-830365603409/500000000000 : ℚ))
      (b := (-13170064457/62500000000 : ℚ)) (t := (21448631014169/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_09 :
    Real.log 2 * nodeT 56 * nodeT 9 ≤
      Real.binEntropy (nodeX 56 * nodeX 9 + nodeF 56 * nodeF 9) := by
  have hp : Real.log ((171/800 : ℚ) : ℝ) ≤ ((-771474085581/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((629/800 : ℚ) : ℝ) ≤ ((-60120117741/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (171/800 : ℚ)) (a := (-771474085581/500000000000 : ℚ))
      (b := (-60120117741/250000000000 : ℚ)) (t := (46026885836507/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_10 :
    Real.log 2 * nodeT 56 * nodeT 10 ≤
      Real.binEntropy (nodeX 56 * nodeX 10 + nodeF 56 * nodeF 10) := by
  have hp : Real.log ((19/80 : ℚ) : ℝ) ≤ ((-89849228469/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61/80 : ℚ) : ℝ) ≤ ((-271152770497/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/80 : ℚ)) (a := (-89849228469/62500000000 : ℚ))
      (b := (-271152770497/1000000000000 : ℚ)) (t := (24448317520299/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_11 :
    Real.log 2 * nodeT 56 * nodeT 11 ≤
      Real.binEntropy (nodeX 56 * nodeX 11 + nodeF 56 * nodeF 11) := by
  have hp : Real.log ((209/800 : ℚ) : ℝ) ≤ ((-13422774757/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((591/800 : ℚ) : ℝ) ≤ ((-151397855129/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (209/800 : ℚ)) (a := (-13422774757/10000000000 : ℚ))
      (b := (-151397855129/500000000000 : ℚ)) (t := (51526947080081/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_12 :
    Real.log 2 * nodeT 56 * nodeT 12 ≤
      Real.binEntropy (nodeX 56 * nodeX 12 + nodeF 56 * nodeF 12) := by
  have hp : Real.log ((57/200 : ℚ) : ℝ) ≤ ((-125526609871/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((143/200 : ℚ) : ℝ) ≤ ((-67094547257/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/200 : ℚ)) (a := (-125526609871/100000000000 : ℚ))
      (b := (-67094547257/200000000000 : ℚ)) (t := (53934287333931/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_13 :
    Real.log 2 * nodeT 56 * nodeT 13 ≤
      Real.binEntropy (nodeX 56 * nodeX 13 + nodeF 56 * nodeF 13) := by
  have hp : Real.log ((247/800 : ℚ) : ℝ) ≤ ((-293805847759/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((553/800 : ℚ) : ℝ) ≤ ((-184626863071/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (247/800 : ℚ)) (a := (-293805847759/250000000000 : ℚ))
      (b := (-184626863071/500000000000 : ℚ)) (t := (28066056639451/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_14 :
    Real.log 2 * nodeT 56 * nodeT 14 ≤
      Real.binEntropy (nodeX 56 * nodeX 14 + nodeF 56 * nodeF 14) := by
  have hp : Real.log ((133/400 : ℚ) : ℝ) ≤ ((-1101115418883/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((267/400 : ℚ) : ℝ) ≤ ((-6315873261/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/400 : ℚ)) (a := (-1101115418883/1000000000000 : ℚ))
      (b := (-6315873261/15625000000 : ℚ)) (t := (29065780132037/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_15 :
    Real.log 2 * nodeT 56 * nodeT 15 ≤
      Real.binEntropy (nodeX 56 * nodeX 15 + nodeF 56 * nodeF 15) := by
  have hp : Real.log ((57/160 : ℚ) : ℝ) ≤ ((-258030636849/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((103/160 : ℚ) : ℝ) ≤ ((-440444827001/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/160 : ℚ)) (a := (-258030636849/250000000000 : ℚ))
      (b := (-440444827001/1000000000000 : ℚ)) (t := (59941916800143/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_16 :
    Real.log 2 * nodeT 56 * nodeT 16 ≤
      Real.binEntropy (nodeX 56 * nodeX 16 + nodeF 56 * nodeF 16) := by
  have hp : Real.log ((19/50 : ℚ) : ℝ) ≤ ((-483792013129/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/50 : ℚ) : ℝ) ≤ ((-478035800939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/50 : ℚ)) (a := (-483792013129/500000000000 : ℚ))
      (b := (-478035800939/1000000000000 : ℚ)) (t := (12314195526293/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_17 :
    Real.log 2 * nodeT 56 * nodeT 17 ≤
      Real.binEntropy (nodeX 56 * nodeX 17 + nodeF 56 * nodeF 17) := by
  have hp : Real.log ((323/800 : ℚ) : ℝ) ≤ ((-453479702221/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((477/800 : ℚ) : ℝ) ≤ ((-64636904597/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (323/800 : ℚ)) (a := (-453479702221/500000000000 : ℚ))
      (b := (-64636904597/125000000000 : ℚ)) (t := (63025322119783/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_18 :
    Real.log 2 * nodeT 56 * nodeT 18 ≤
      Real.binEntropy (nodeX 56 * nodeX 18 + nodeF 56 * nodeF 18) := by
  have hp : Real.log ((171/400 : ℚ) : ℝ) ≤ ((-424900495301/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((229/400 : ℚ) : ℝ) ≤ ((-11154850871/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (171/400 : ℚ)) (a := (-424900495301/500000000000 : ℚ))
      (b := (-11154850871/20000000000 : ℚ)) (t := (16077617602677/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_19 :
    Real.log 2 * nodeT 56 * nodeT 19 ≤
      Real.binEntropy (nodeX 56 * nodeX 19 + nodeF 56 * nodeF 19) := by
  have hp : Real.log ((361/800 : ℚ) : ℝ) ≤ ((-198933442333/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((439/800 : ℚ) : ℝ) ≤ ((-600112314589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (361/800 : ℚ)) (a := (-198933442333/250000000000 : ℚ))
      (b := (-600112314589/1000000000000 : ℚ)) (t := (13086214709887/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_20 :
    Real.log 2 * nodeT 56 * nodeT 20 ≤
      Real.binEntropy (nodeX 56 * nodeX 20 + nodeF 56 * nodeF 20) := by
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
      (b := (-644357016387/1000000000000 : ℚ)) (t := (13278204423659/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_21 :
    Real.log 2 * nodeT 56 * nodeT 21 ≤
      Real.binEntropy (nodeX 56 * nodeX 21 + nodeF 56 * nodeF 21) := by
  have hp : Real.log ((399/800 : ℚ) : ℝ) ≤ ((-27826012431/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((401/800 : ℚ) : ℝ) ≤ ((-345325150179/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (399/800 : ℚ)) (a := (-27826012431/40000000000 : ℚ))
      (b := (-345325150179/500000000000 : ℚ)) (t := (33535441354279/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_22 :
    Real.log 2 * nodeT 56 * nodeT 22 ≤
      Real.binEntropy (nodeX 56 * nodeX 22 + nodeF 56 * nodeF 22) := by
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
      (b := (-700171795493/1000000000000 : ℚ)) (t := (33589149044049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_23 :
    Real.log 2 * nodeT 56 * nodeT 23 ≤
      Real.binEntropy (nodeX 56 * nodeX 23 + nodeF 56 * nodeF 23) := by
  have hp : Real.log ((513/1000 : ℚ) : ℝ) ≤ ((-41717464613/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((487/1000 : ℚ) : ℝ) ≤ ((-89936394487/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (513/1000 : ℚ)) (a := (-41717464613/62500000000 : ℚ))
      (b := (-89936394487/125000000000 : ℚ)) (t := (8420788618941/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_24 :
    Real.log 2 * nodeT 56 * nodeT 24 ≤
      Real.binEntropy (nodeX 56 * nodeX 24 + nodeF 56 * nodeF 24) := by
  have hp : Real.log ((209/400 : ℚ) : ℝ) ≤ ((-32456514757/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191/400 : ℚ) : ℝ) ≤ ((-369595559529/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (209/400 : ℚ)) (a := (-32456514757/50000000000 : ℚ))
      (b := (-369595559529/500000000000 : ℚ)) (t := (67522971091359/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_25 :
    Real.log 2 * nodeT 56 * nodeT 25 ≤
      Real.binEntropy (nodeX 56 * nodeX 25 + nodeF 56 * nodeF 25) := by
  have hp : Real.log ((133/250 : ℚ) : ℝ) ≤ ((-631111789637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((117/250 : ℚ) : ℝ) ≤ ((-759286983061/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/250 : ℚ)) (a := (-631111789637/1000000000000 : ℚ))
      (b := (-759286983061/1000000000000 : ℚ)) (t := (33822991374729/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_26 :
    Real.log 2 * nodeT 56 * nodeT 26 ≤
      Real.binEntropy (nodeX 56 * nodeX 26 + nodeF 56 * nodeF 26) := by
  have hp : Real.log ((1083/2000 : ℚ) : ℝ) ≤ ((-306706106269/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((917/2000 : ℚ) : ℝ) ≤ ((-389897493641/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1083/2000 : ℚ)) (a := (-306706106269/500000000000 : ℚ))
      (b := (-389897493641/500000000000 : ℚ)) (t := (33871538780779/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_27 :
    Real.log 2 * nodeT 56 * nodeT 27 ≤
      Real.binEntropy (nodeX 56 * nodeX 27 + nodeF 56 * nodeF 27) := by
  have hp : Real.log ((437/800 : ℚ) : ℝ) ≤ ((-604678532569/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((363/800 : ℚ) : ℝ) ≤ ((-3951044467/5000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (437/800 : ℚ)) (a := (-604678532569/1000000000000 : ℚ))
      (b := (-3951044467/5000000000 : ℚ)) (t := (67783042601/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_28 :
    Real.log 2 * nodeT 56 * nodeT 28 ≤
      Real.binEntropy (nodeX 56 * nodeX 28 + nodeF 56 * nodeF 28) := by
  have hp : Real.log ((551/1000 : ℚ) : ℝ) ≤ ((-298010234913/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((449/1000 : ℚ) : ℝ) ≤ ((-200183097809/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (551/1000 : ℚ)) (a := (-298010234913/500000000000 : ℚ))
      (b := (-200183097809/250000000000 : ℚ)) (t := (33907416332327/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_29 :
    Real.log 2 * nodeT 56 * nodeT 29 ≤
      Real.binEntropy (nodeX 56 * nodeX 29 + nodeF 56 * nodeF 29) := by
  have hp : Real.log ((1121/2000 : ℚ) : ℝ) ≤ ((-289463018233/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((879/2000 : ℚ) : ℝ) ≤ ((-822117561853/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1121/2000 : ℚ)) (a := (-289463018233/500000000000 : ℚ))
      (b := (-822117561853/1000000000000 : ℚ)) (t := (6786404547571/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_30 :
    Real.log 2 * nodeT 56 * nodeT 30 ≤
      Real.binEntropy (nodeX 56 * nodeX 30 + nodeF 56 * nodeF 30) := by
  have hp : Real.log ((57/100 : ℚ) : ℝ) ≤ ((-11242378363/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/100 : ℚ) : ℝ) ≤ ((-843970070291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/100 : ℚ)) (a := (-11242378363/20000000000 : ℚ))
      (b := (-843970070291/1000000000000 : ℚ)) (t := (33942112450497/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_31 :
    Real.log 2 * nodeT 56 * nodeT 31 ≤
      Real.binEntropy (nodeX 56 * nodeX 31 + nodeF 56 * nodeF 31) := by
  have hp : Real.log ((1159/2000 : ℚ) : ℝ) ≤ ((-545589616199/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((841/2000 : ℚ) : ℝ) ≤ ((-433155399783/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1159/2000 : ℚ)) (a := (-545589616199/1000000000000 : ℚ))
      (b := (-433155399783/500000000000 : ℚ)) (t := (530416057793/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_32 :
    Real.log 2 * nodeT 56 * nodeT 32 ≤
      Real.binEntropy (nodeX 56 * nodeX 32 + nodeF 56 * nodeF 32) := by
  have hp : Real.log ((589/1000 : ℚ) : ℝ) ≤ ((-529329095327/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((411/1000 : ℚ) : ℝ) ≤ ((-444581032241/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (589/1000 : ℚ)) (a := (-529329095327/1000000000000 : ℚ))
      (b := (-444581032241/500000000000 : ℚ)) (t := (339485560153/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_33 :
    Real.log 2 * nodeT 56 * nodeT 33 ≤
      Real.binEntropy (nodeX 56 * nodeX 33 + nodeF 56 * nodeF 33) := by
  have hp : Real.log ((19/32 : ℚ) : ℝ) ≤ ((-52129692363/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/32 : ℚ) : ℝ) ≤ ((-180157309067/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/32 : ℚ)) (a := (-52129692363/100000000000 : ℚ))
      (b := (-180157309067/200000000000 : ℚ)) (t := (33948956616273/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_34 :
    Real.log 2 * nodeT 56 * nodeT 34 ≤
      Real.binEntropy (nodeX 56 * nodeX 34 + nodeF 56 * nodeF 34) := by
  have hp : Real.log ((1197/2000 : ℚ) : ℝ) ≤ ((-513328753981/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((803/2000 : ℚ) : ℝ) ≤ ((-114068468199/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1197/2000 : ℚ)) (a := (-513328753981/1000000000000 : ℚ))
      (b := (-114068468199/125000000000 : ℚ)) (t := (33949146731989/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_35 :
    Real.log 2 * nodeT 56 * nodeT 35 ≤
      Real.binEntropy (nodeX 56 * nodeX 35 + nodeF 56 * nodeF 35) := by
  have hp : Real.log ((76/125 : ℚ) : ℝ) ≤ ((-124395099253/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/125 : ℚ) : ℝ) ≤ ((-234123359797/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76/125 : ℚ)) (a := (-124395099253/250000000000 : ℚ))
      (b := (-234123359797/250000000000 : ℚ)) (t := (67898463210153/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_36 :
    Real.log 2 * nodeT 56 * nodeT 36 ≤
      Real.binEntropy (nodeX 56 * nodeX 36 + nodeF 56 * nodeF 36) := by
  have hp : Real.log ((247/400 : ℚ) : ℝ) ≤ ((-482076210477/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((153/400 : ℚ) : ℝ) ≤ ((-60064164107/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (247/400 : ℚ)) (a := (-482076210477/1000000000000 : ℚ))
      (b := (-60064164107/62500000000 : ℚ)) (t := (67898463210153/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_37 :
    Real.log 2 * nodeT 56 * nodeT 37 ≤
      Real.binEntropy (nodeX 56 * nodeX 37 + nodeF 56 * nodeF 37) := by
  have hp : Real.log ((627/1000 : ℚ) : ℝ) ≤ ((-233404369173/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373/1000 : ℚ) : ℝ) ≤ ((-197235371867/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (627/1000 : ℚ)) (a := (-233404369173/500000000000 : ℚ))
      (b := (-197235371867/200000000000 : ℚ)) (t := (33949146731989/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_38 :
    Real.log 2 * nodeT 56 * nodeT 38 ≤
      Real.binEntropy (nodeX 56 * nodeX 38 + nodeF 56 * nodeF 38) := by
  have hp : Real.log ((1273/2000 : ℚ) : ℝ) ≤ ((-451770860981/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((727/2000 : ℚ) : ℝ) ≤ ((-202395196401/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1273/2000 : ℚ)) (a := (-451770860981/1000000000000 : ℚ))
      (b := (-202395196401/200000000000 : ℚ)) (t := (339485560153/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_39 :
    Real.log 2 * nodeT 56 * nodeT 39 ≤
      Real.binEntropy (nodeX 56 * nodeX 39 + nodeF 56 * nodeF 39) := by
  have hp : Real.log ((513/800 : ℚ) : ℝ) ≤ ((-222167941247/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((287/800 : ℚ) : ℝ) ≤ ((-205025902381/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (513/800 : ℚ)) (a := (-222167941247/500000000000 : ℚ))
      (b := (-205025902381/200000000000 : ℚ)) (t := (13579130442699/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_40 :
    Real.log 2 * nodeT 56 * nodeT 40 ≤
      Real.binEntropy (nodeX 56 * nodeX 40 + nodeF 56 * nodeF 40) := by
  have hp : Real.log ((323/500 : ℚ) : ℝ) ≤ ((-109238943799/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((177/500 : ℚ) : ℝ) ≤ ((-207691673169/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (323/500 : ℚ)) (a := (-109238943799/250000000000 : ℚ))
      (b := (-207691673169/200000000000 : ℚ)) (t := (530416057793/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_41 :
    Real.log 2 * nodeT 56 * nodeT 41 ≤
      Real.binEntropy (nodeX 56 * nodeX 41 + nodeF 56 * nodeF 41) := by
  have hp : Real.log ((1311/2000 : ℚ) : ℝ) ≤ ((-16894279031/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((689/2000 : ℚ) : ℝ) ≤ ((-42626447541/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1311/2000 : ℚ)) (a := (-16894279031/40000000000 : ℚ))
      (b := (-42626447541/40000000000 : ℚ)) (t := (33942112450497/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_42 :
    Real.log 2 * nodeT 56 * nodeT 42 ≤
      Real.binEntropy (nodeX 56 * nodeX 42 + nodeF 56 * nodeF 42) := by
  have hp : Real.log ((133/200 : ℚ) : ℝ) ≤ ((-407968238323/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67/200 : ℚ) : ℝ) ≤ ((-546812373577/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/200 : ℚ)) (a := (-407968238323/1000000000000 : ℚ))
      (b := (-546812373577/500000000000 : ℚ)) (t := (67866673146499/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_43 :
    Real.log 2 * nodeT 56 * nodeT 43 ≤
      Real.binEntropy (nodeX 56 * nodeX 43 + nodeF 56 * nodeF 43) := by
  have hp : Real.log ((1349/2000 : ℚ) : ℝ) ≤ ((-393783603331/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((651/2000 : ℚ) : ℝ) ≤ ((-112239281733/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1349/2000 : ℚ)) (a := (-393783603331/1000000000000 : ℚ))
      (b := (-112239281733/100000000000 : ℚ)) (t := (33918212189057/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_44 :
    Real.log 2 * nodeT 56 * nodeT 44 ≤
      Real.binEntropy (nodeX 56 * nodeX 44 + nodeF 56 * nodeF 44) := by
  have hp : Real.log ((171/250 : ℚ) : ℝ) ≤ ((-94949340339/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79/250 : ℚ) : ℝ) ≤ ((-72000816587/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (171/250 : ℚ)) (a := (-94949340339/250000000000 : ℚ))
      (b := (-72000816587/62500000000 : ℚ)) (t := (67788413369977/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_45 :
    Real.log 2 * nodeT 56 * nodeT 45 ≤
      Real.binEntropy (nodeX 56 * nodeX 45 + nodeF 56 * nodeF 45) := by
  have hp : Real.log ((551/800 : ℚ) : ℝ) ≤ ((-23304807407/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((249/800 : ℚ) : ℝ) ≤ ((-1458948539/1250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (551/800 : ℚ)) (a := (-23304807407/62500000000 : ℚ))
      (b := (-1458948539/1250000000 : ℚ)) (t := (529343261967/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_46 :
    Real.log 2 * nodeT 56 * nodeT 46 ≤
      Real.binEntropy (nodeX 56 * nodeX 46 + nodeF 56 * nodeF 46) := by
  have hp : Real.log ((1387/2000 : ℚ) : ℝ) ≤ ((-45750504903/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((613/2000 : ℚ) : ℝ) ≤ ((-591268761801/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1387/2000 : ℚ)) (a := (-45750504903/125000000000 : ℚ))
      (b := (-591268761801/500000000000 : ℚ)) (t := (4232294960969/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_47 :
    Real.log 2 * nodeT 56 * nodeT 47 ≤
      Real.binEntropy (nodeX 56 * nodeX 47 + nodeF 56 * nodeF 47) := by
  have hp : Real.log ((703/1000 : ℚ) : ℝ) ≤ ((-11012449599/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((297/1000 : ℚ) : ℝ) ≤ ((-75876446261/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (703/1000 : ℚ)) (a := (-11012449599/31250000000 : ℚ))
      (b := (-75876446261/62500000000 : ℚ)) (t := (16903616069921/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_48 :
    Real.log 2 * nodeT 56 * nodeT 48 ≤
      Real.binEntropy (nodeX 56 * nodeX 48 + nodeF 56 * nodeF 48) := by
  have hp : Real.log ((57/80 : ℚ) : ℝ) ≤ ((-84743841709/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/80 : ℚ) : ℝ) ≤ ((-1246532418741/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/80 : ℚ)) (a := (-84743841709/250000000000 : ℚ))
      (b := (-1246532418741/1000000000000 : ℚ)) (t := (13494759803877/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_49 :
    Real.log 2 * nodeT 56 * nodeT 49 ≤
      Real.binEntropy (nodeX 56 * nodeX 49 + nodeF 56 * nodeF 49) := by
  have hp : Real.log ((589/800 : ℚ) : ℝ) ≤ ((-306185544013/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((211/800 : ℚ) : ℝ) ≤ ((-333188398547/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (589/800 : ℚ)) (a := (-306185544013/1000000000000 : ℚ))
      (b := (-333188398547/250000000000 : ℚ)) (t := (3344617523577/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_50 :
    Real.log 2 * nodeT 56 * nodeT 50 ≤
      Real.binEntropy (nodeX 56 * nodeX 50 + nodeF 56 * nodeF 50) := by
  have hp : Real.log ((19/25 : ℚ) : ℝ) ≤ ((-137218422849/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6/25 : ℚ) : ℝ) ≤ ((-1427116355637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/25 : ℚ)) (a := (-137218422849/500000000000 : ℚ))
      (b := (-1427116355637/1000000000000 : ℚ)) (t := (65923894224389/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_51 :
    Real.log 2 * nodeT 56 * nodeT 51 ≤
      Real.binEntropy (nodeX 56 * nodeX 51 + nodeF 56 * nodeF 51) := by
  have hp : Real.log ((627/800 : ℚ) : ℝ) ≤ ((-30458148379/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((173/800 : ℚ) : ℝ) ≤ ((-1531320133167/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (627/800 : ℚ)) (a := (-30458148379/125000000000 : ℚ))
      (b := (-1531320133167/1000000000000 : ℚ)) (t := (16136607793413/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_52 :
    Real.log 2 * nodeT 56 * nodeT 52 ≤
      Real.binEntropy (nodeX 56 * nodeX 52 + nodeF 56 * nodeF 52) := by
  have hp : Real.log ((323/400 : ℚ) : ℝ) ≤ ((-106906111941/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((77/400 : ℚ) : ℝ) ≤ ((-1647659125251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (323/400 : ℚ)) (a := (-106906111941/500000000000 : ℚ))
      (b := (-1647659125251/1000000000000 : ℚ)) (t := (62673703103041/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_53 :
    Real.log 2 * nodeT 56 * nodeT 53 ≤
      Real.binEntropy (nodeX 56 * nodeX 53 + nodeF 56 * nodeF 53) := by
  have hp : Real.log ((133/160 : ℚ) : ℝ) ≤ ((-184824687009/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27/160 : ℚ) : ℝ) ≤ ((-889668474613/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/160 : ℚ)) (a := (-184824687009/1000000000000 : ℚ))
      (b := (-889668474613/500000000000 : ℚ)) (t := (60179656503001/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_54 :
    Real.log 2 * nodeT 56 * nodeT 54 ≤
      Real.binEntropy (nodeX 56 * nodeX 54 + nodeF 56 * nodeF 54) := by
  have hp : Real.log ((171/200 : ℚ) : ℝ) ≤ ((-78326905021/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/200 : ℚ) : ℝ) ≤ ((-965510768279/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (171/200 : ℚ)) (a := (-78326905021/500000000000 : ℚ))
      (b := (-965510768279/500000000000 : ℚ)) (t := (56867609875483/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_55 :
    Real.log 2 * nodeT 56 * nodeT 55 ≤
      Real.binEntropy (nodeX 56 * nodeX 55 + nodeF 56 * nodeF 55) := by
  have hp : Real.log ((703/800 : ℚ) : ℝ) ≤ ((-64627417927/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97/800 : ℚ) : ℝ) ≤ ((-2109900749161/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (703/800 : ℚ)) (a := (-64627417927/500000000000 : ℚ))
      (b := (-2109900749161/1000000000000 : ℚ)) (t := (52399972027647/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_56_56 :
    Real.log 2 * nodeT 56 * nodeT 56 ≤
      Real.binEntropy (nodeX 56 * nodeX 56 + nodeF 56 * nodeF 56) := by
  have hp : Real.log ((361/400 : ℚ) : ℝ) ≤ ((-25646647193/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39/400 : ℚ) : ℝ) ≤ ((-93116116039/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (361/400 : ℚ)) (a := (-25646647193/250000000000 : ℚ))
      (b := (-93116116039/40000000000 : ℚ)) (t := (46102022283409/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_56 (j : ℕ) (hj : j ≤ 56) :
    Real.log 2 * nodeT 56 * nodeT j ≤
      Real.binEntropy (nodeX 56 * nodeX j + nodeF 56 * nodeF j) := by
  interval_cases j
  · exact pair_56_00
  · exact pair_56_01
  · exact pair_56_02
  · exact pair_56_03
  · exact pair_56_04
  · exact pair_56_05
  · exact pair_56_06
  · exact pair_56_07
  · exact pair_56_08
  · exact pair_56_09
  · exact pair_56_10
  · exact pair_56_11
  · exact pair_56_12
  · exact pair_56_13
  · exact pair_56_14
  · exact pair_56_15
  · exact pair_56_16
  · exact pair_56_17
  · exact pair_56_18
  · exact pair_56_19
  · exact pair_56_20
  · exact pair_56_21
  · exact pair_56_22
  · exact pair_56_23
  · exact pair_56_24
  · exact pair_56_25
  · exact pair_56_26
  · exact pair_56_27
  · exact pair_56_28
  · exact pair_56_29
  · exact pair_56_30
  · exact pair_56_31
  · exact pair_56_32
  · exact pair_56_33
  · exact pair_56_34
  · exact pair_56_35
  · exact pair_56_36
  · exact pair_56_37
  · exact pair_56_38
  · exact pair_56_39
  · exact pair_56_40
  · exact pair_56_41
  · exact pair_56_42
  · exact pair_56_43
  · exact pair_56_44
  · exact pair_56_45
  · exact pair_56_46
  · exact pair_56_47
  · exact pair_56_48
  · exact pair_56_49
  · exact pair_56_50
  · exact pair_56_51
  · exact pair_56_52
  · exact pair_56_53
  · exact pair_56_54
  · exact pair_56_55
  · exact pair_56_56

end Frankl.Certificate
