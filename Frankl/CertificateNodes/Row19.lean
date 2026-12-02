import Frankl.CertificateNodes.Row17

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_19_00 :
    Real.log 2 * nodeT 19 * nodeT 0 ≤
      Real.binEntropy (nodeX 19 * nodeX 0 + nodeF 19 * nodeF 0) := by
  have h : 0 ≤ nodeX 19 * nodeX 0 + nodeF 19 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 19 * nodeX 0 + nodeF 19 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_19_01 :
    Real.log 2 * nodeT 19 * nodeT 1 ≤
      Real.binEntropy (nodeX 19 * nodeX 1 + nodeF 19 * nodeF 1) := by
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
      (b := (-961463113/40000000000 : ℚ)) (t := (56719129709/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_02 :
    Real.log 2 * nodeT 19 * nodeT 2 ≤
      Real.binEntropy (nodeX 19 * nodeX 2 + nodeF 19 * nodeF 2) := by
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
      (b := (-24332585989/500000000000 : ℚ)) (t := (32087967329/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_03 :
    Real.log 2 * nodeT 19 * nodeT 3 ≤
      Real.binEntropy (nodeX 19 * nodeX 3 + nodeF 19 * nodeF 3) := by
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
      (b := (-73915682947/1000000000000 : ℚ)) (t := (574879380559/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_04 :
    Real.log 2 * nodeT 19 * nodeT 4 ≤
      Real.binEntropy (nodeX 19 * nodeX 4 + nodeF 19 * nodeF 4) := by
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
      (b := (-99820335279/1000000000000 : ℚ)) (t := (3624190300709/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_05 :
    Real.log 2 * nodeT 19 * nodeT 5 ≤
      Real.binEntropy (nodeX 19 * nodeX 5 + nodeF 19 * nodeF 5) := by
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
      (b := (-31603481213/250000000000 : ℚ)) (t := (539540022703/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_06 :
    Real.log 2 * nodeT 19 * nodeT 6 ≤
      Real.binEntropy (nodeX 19 * nodeX 6 + nodeF 19 * nodeF 6) := by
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
      (b := (-153734099939/1000000000000 : ℚ)) (t := (2479272969943/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_07 :
    Real.log 2 * nodeT 19 * nodeT 7 ≤
      Real.binEntropy (nodeX 19 * nodeX 7 + nodeF 19 * nodeF 7) := by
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
      (b := (-181821681749/1000000000000 : ℚ)) (t := (5555793807971/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_08 :
    Real.log 2 * nodeT 19 * nodeT 8 ≤
      Real.binEntropy (nodeX 19 * nodeX 8 + nodeF 19 * nodeF 8) := by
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
      (b := (-13170064457/62500000000 : ℚ)) (t := (6088266344567/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_09 :
    Real.log 2 * nodeT 19 * nodeT 9 ≤
      Real.binEntropy (nodeX 19 * nodeX 9 + nodeF 19 * nodeF 9) := by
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
      (b := (-60120117741/250000000000 : ℚ)) (t := (13064886975701/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_10 :
    Real.log 2 * nodeT 19 * nodeT 10 ≤
      Real.binEntropy (nodeX 19 * nodeX 10 + nodeF 19 * nodeF 10) := by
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
      (b := (-271152770497/1000000000000 : ℚ)) (t := (6939737489157/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_11 :
    Real.log 2 * nodeT 19 * nodeT 11 ≤
      Real.binEntropy (nodeX 19 * nodeX 11 + nodeF 19 * nodeF 11) := by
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
      (b := (-151397855129/500000000000 : ℚ)) (t := (14626097933183/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_12 :
    Real.log 2 * nodeT 19 * nodeT 12 ≤
      Real.binEntropy (nodeX 19 * nodeX 12 + nodeF 19 * nodeF 12) := by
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
      (b := (-67094547257/200000000000 : ℚ)) (t := (15309429593733/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_13 :
    Real.log 2 * nodeT 19 * nodeT 13 ≤
      Real.binEntropy (nodeX 19 * nodeX 13 + nodeF 19 * nodeF 13) := by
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
      (b := (-184626863071/500000000000 : ℚ)) (t := (7966644955093/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_14 :
    Real.log 2 * nodeT 19 * nodeT 14 ≤
      Real.binEntropy (nodeX 19 * nodeX 14 + nodeF 19 * nodeF 14) := by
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
      (b := (-6315873261/15625000000 : ℚ)) (t := (8250419844491/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_15 :
    Real.log 2 * nodeT 19 * nodeT 15 ≤
      Real.binEntropy (nodeX 19 * nodeX 15 + nodeF 19 * nodeF 15) := by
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
      (b := (-440444827001/1000000000000 : ℚ)) (t := (17014715505249/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_16 :
    Real.log 2 * nodeT 19 * nodeT 16 ≤
      Real.binEntropy (nodeX 19 * nodeX 16 + nodeF 19 * nodeF 16) := by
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
      (b := (-478035800939/1000000000000 : ℚ)) (t := (3495425984699/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_17 :
    Real.log 2 * nodeT 19 * nodeT 17 ≤
      Real.binEntropy (nodeX 19 * nodeX 17 + nodeF 19 * nodeF 17) := by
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
      (b := (-64636904597/125000000000 : ℚ)) (t := (17889950517769/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_18 :
    Real.log 2 * nodeT 19 * nodeT 18 ≤
      Real.binEntropy (nodeX 19 * nodeX 18 + nodeF 19 * nodeF 18) := by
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
      (b := (-11154850871/20000000000 : ℚ)) (t := (4563686050011/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_19_19 :
    Real.log 2 * nodeT 19 * nodeT 19 ≤
      Real.binEntropy (nodeX 19 * nodeX 19 + nodeF 19 * nodeF 19) := by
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
      (b := (-600112314589/1000000000000 : ℚ)) (t := (3714566237041/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_19 (j : ℕ) (hj : j ≤ 19) :
    Real.log 2 * nodeT 19 * nodeT j ≤
      Real.binEntropy (nodeX 19 * nodeX j + nodeF 19 * nodeF j) := by
  interval_cases j
  · exact pair_19_00
  · exact pair_19_01
  · exact pair_19_02
  · exact pair_19_03
  · exact pair_19_04
  · exact pair_19_05
  · exact pair_19_06
  · exact pair_19_07
  · exact pair_19_08
  · exact pair_19_09
  · exact pair_19_10
  · exact pair_19_11
  · exact pair_19_12
  · exact pair_19_13
  · exact pair_19_14
  · exact pair_19_15
  · exact pair_19_16
  · exact pair_19_17
  · exact pair_19_18
  · exact pair_19_19

end Frankl.Certificate
