import Frankl.CertificateNodes.Row55

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_57_00 :
    Real.log 2 * nodeT 57 * nodeT 0 ≤
      Real.binEntropy (nodeX 57 * nodeX 0 + nodeF 57 * nodeF 0) := by
  have h : 0 ≤ nodeX 57 * nodeX 0 + nodeF 57 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 57 * nodeX 0 + nodeF 57 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_57_01 :
    Real.log 2 * nodeT 57 * nodeT 1 ≤
      Real.binEntropy (nodeX 57 * nodeX 1 + nodeF 57 * nodeF 1) := by
  have hp : Real.log ((39/1600 : ℚ) : ℝ) ≤ ((-742839452419/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1561/1600 : ℚ) : ℝ) ≤ ((-24676987709/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/1600 : ℚ)) (a := (-742839452419/200000000000 : ℚ))
      (b := (-24676987709/1000000000000 : ℚ)) (t := (156759071723/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_02 :
    Real.log 2 * nodeT 57 * nodeT 2 ≤
      Real.binEntropy (nodeX 57 * nodeX 2 + nodeF 57 * nodeF 2) := by
  have hp : Real.log ((39/800 : ℚ) : ℝ) ≤ ((-604210016307/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((761/800 : ℚ) : ℝ) ≤ ((-49978369803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/800 : ℚ)) (a := (-604210016307/200000000000 : ℚ))
      (b := (-49978369803/1000000000000 : ℚ)) (t := (88684011863/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_03 :
    Real.log 2 * nodeT 57 * nodeT 3 ≤
      Real.binEntropy (nodeX 57 * nodeX 3 + nodeF 57 * nodeF 3) := by
  have hp : Real.log ((117/1600 : ℚ) : ℝ) ≤ ((-2615584973427/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1483/1600 : ℚ) : ℝ) ≤ ((-37968283043/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/1600 : ℚ)) (a := (-2615584973427/1000000000000 : ℚ))
      (b := (-37968283043/500000000000 : ℚ)) (t := (1588838871673/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_04 :
    Real.log 2 * nodeT 57 * nodeT 4 ≤
      Real.binEntropy (nodeX 57 * nodeX 4 + nodeF 57 * nodeF 4) := by
  have hp : Real.log ((39/400 : ℚ) : ℝ) ≤ ((-93116116039/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((361/400 : ℚ) : ℝ) ≤ ((-25646647193/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/400 : ℚ)) (a := (-93116116039/40000000000 : ℚ))
      (b := (-25646647193/250000000000 : ℚ)) (t := (10016456708723/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_05 :
    Real.log 2 * nodeT 57 * nodeT 5 ≤
      Real.binEntropy (nodeX 57 * nodeX 5 + nodeF 57 * nodeF 5) := by
  have hp : Real.log ((39/320 : ℚ) : ℝ) ≤ ((-2104759349661/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((281/320 : ℚ) : ℝ) ≤ ((-129966326457/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/320 : ℚ)) (a := (-2104759349661/1000000000000 : ℚ))
      (b := (-129966326457/1000000000000 : ℚ)) (t := (1491168738841/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_06 :
    Real.log 2 * nodeT 57 * nodeT 6 ≤
      Real.binEntropy (nodeX 57 * nodeX 6 + nodeF 57 * nodeF 6) := by
  have hp : Real.log ((117/800 : ℚ) : ℝ) ≤ ((-1922437792867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((683/800 : ℚ) : ℝ) ≤ ((-79058434047/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/800 : ℚ)) (a := (-1922437792867/1000000000000 : ℚ))
      (b := (-79058434047/500000000000 : ℚ)) (t := (6852159603121/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_07 :
    Real.log 2 * nodeT 57 * nodeT 7 ≤
      Real.binEntropy (nodeX 57 * nodeX 7 + nodeF 57 * nodeF 7) := by
  have hp : Real.log ((273/1600 : ℚ) : ℝ) ≤ ((-1768287113039/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1327/1600 : ℚ) : ℝ) ≤ ((-46770718473/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (273/1600 : ℚ)) (a := (-1768287113039/1000000000000 : ℚ))
      (b := (-46770718473/250000000000 : ℚ)) (t := (15354979607237/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_08 :
    Real.log 2 * nodeT 57 * nodeT 8 ≤
      Real.binEntropy (nodeX 57 * nodeX 8 + nodeF 57 * nodeF 8) := by
  have hp : Real.log ((39/200 : ℚ) : ℝ) ≤ ((-326951144083/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((161/200 : ℚ) : ℝ) ≤ ((-5422825039/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/200 : ℚ)) (a := (-326951144083/200000000000 : ℚ))
      (b := (-5422825039/25000000000 : ℚ)) (t := (16826615384849/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_09 :
    Real.log 2 * nodeT 57 * nodeT 9 ≤
      Real.binEntropy (nodeX 57 * nodeX 9 + nodeF 57 * nodeF 9) := by
  have hp : Real.log ((351/1600 : ℚ) : ℝ) ≤ ((-1516972684759/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1249/1600 : ℚ) : ℝ) ≤ ((-247660398099/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (351/1600 : ℚ)) (a := (-1516972684759/1000000000000 : ℚ))
      (b := (-247660398099/1000000000000 : ℚ)) (t := (36108444628547/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_10 :
    Real.log 2 * nodeT 57 * nodeT 10 ≤
      Real.binEntropy (nodeX 57 * nodeX 10 + nodeF 57 * nodeF 10) := by
  have hp : Real.log ((39/160 : ℚ) : ℝ) ≤ ((-1411612169101/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((121/160 : ℚ) : ℝ) ≤ ((-139691634817/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/160 : ℚ)) (a := (-1411612169101/1000000000000 : ℚ))
      (b := (-139691634817/500000000000 : ℚ)) (t := (19179892434579/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_11 :
    Real.log 2 * nodeT 57 * nodeT 11 ≤
      Real.binEntropy (nodeX 57 * nodeX 11 + nodeF 57 * nodeF 11) := by
  have hp : Real.log ((429/1600 : ℚ) : ℝ) ≤ ((-82268874331/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1171/1600 : ℚ) : ℝ) ≤ ((-312145544627/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (429/1600 : ℚ)) (a := (-82268874331/62500000000 : ℚ))
      (b := (-312145544627/1000000000000 : ℚ)) (t := (40423284819401/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_12 :
    Real.log 2 * nodeT 57 * nodeT 12 ≤
      Real.binEntropy (nodeX 57 * nodeX 12 + nodeF 57 * nodeF 12) := by
  have hp : Real.log ((117/400 : ℚ) : ℝ) ≤ ((-1229290612307/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((283/400 : ℚ) : ℝ) ≤ ((-346017649461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/400 : ℚ)) (a := (-1229290612307/1000000000000 : ℚ))
      (b := (-346017649461/1000000000000 : ℚ)) (t := (42311861695251/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_13 :
    Real.log 2 * nodeT 57 * nodeT 13 ≤
      Real.binEntropy (nodeX 57 * nodeX 13 + nodeF 57 * nodeF 13) := by
  have hp : Real.log ((507/1600 : ℚ) : ℝ) ≤ ((-1149247904633/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1093/1600 : ℚ) : ℝ) ≤ ((-23817338753/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (507/1600 : ℚ)) (a := (-1149247904633/1000000000000 : ℚ))
      (b := (-23817338753/62500000000 : ℚ)) (t := (22018036495171/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_14 :
    Real.log 2 * nodeT 57 * nodeT 14 ≤
      Real.binEntropy (nodeX 57 * nodeX 14 + nodeF 57 * nodeF 14) := by
  have hp : Real.log ((273/800 : ℚ) : ℝ) ≤ ((-1075139932479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((527/800 : ℚ) : ℝ) ≤ ((-417411179123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (273/800 : ℚ)) (a := (-1075139932479/1000000000000 : ℚ))
      (b := (-417411179123/1000000000000 : ℚ)) (t := (22802327235677/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_15 :
    Real.log 2 * nodeT 57 * nodeT 15 ≤
      Real.binEntropy (nodeX 57 * nodeX 15 + nodeF 57 * nodeF 15) := by
  have hp : Real.log ((117/320 : ℚ) : ℝ) ≤ ((-1006147060993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((203/320 : ℚ) : ℝ) ≤ ((-113778754187/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/320 : ℚ)) (a := (-1006147060993/1000000000000 : ℚ))
      (b := (-113778754187/250000000000 : ℚ)) (t := (47024893046103/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_16 :
    Real.log 2 * nodeT 57 * nodeT 16 ≤
      Real.binEntropy (nodeX 57 * nodeX 16 + nodeF 57 * nodeF 16) := by
  have hp : Real.log ((39/100 : ℚ) : ℝ) ≤ ((-188321707971/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61/100 : ℚ) : ℝ) ≤ ((-494296321811/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/100 : ℚ)) (a := (-188321707971/200000000000 : ℚ))
      (b := (-494296321811/1000000000000 : ℚ)) (t := (9660580750253/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_17 :
    Real.log 2 * nodeT 57 * nodeT 17 ≤
      Real.binEntropy (nodeX 57 * nodeX 17 + nodeF 57 * nodeF 17) := by
  have hp : Real.log ((663/1600 : ℚ) : ℝ) ≤ ((-880983918039/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((937/1600 : ℚ) : ℝ) ≤ ((-267537812993/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (663/1600 : ℚ)) (a := (-880983918039/1000000000000 : ℚ))
      (b := (-267537812993/500000000000 : ℚ)) (t := (49443848146543/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_18 :
    Real.log 2 * nodeT 57 * nodeT 18 ≤
      Real.binEntropy (nodeX 57 * nodeX 18 + nodeF 57 * nodeF 18) := by
  have hp : Real.log ((351/800 : ℚ) : ℝ) ≤ ((-823825504199/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((449/800 : ℚ) : ℝ) ≤ ((-288794419961/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (351/800 : ℚ)) (a := (-823825504199/1000000000000 : ℚ))
      (b := (-288794419961/500000000000 : ℚ)) (t := (12613014207117/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_19 :
    Real.log 2 * nodeT 57 * nodeT 19 ≤
      Real.binEntropy (nodeX 57 * nodeX 19 + nodeF 57 * nodeF 19) := by
  have hp : Real.log ((741/1600 : ℚ) : ℝ) ≤ ((-48109892683/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((859/1600 : ℚ) : ℝ) ≤ ((-1943718707/3125000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (741/1600 : ℚ)) (a := (-48109892683/62500000000 : ℚ))
      (b := (-1943718707/3125000000 : ℚ)) (t := (10266235715527/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_20 :
    Real.log 2 * nodeT 57 * nodeT 20 ≤
      Real.binEntropy (nodeX 57 * nodeX 20 + nodeF 57 * nodeF 20) := by
  have hp : Real.log ((39/80 : ℚ) : ℝ) ≤ ((-718464988541/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41/80 : ℚ) : ℝ) ≤ ((-334227283983/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/80 : ℚ)) (a := (-718464988541/1000000000000 : ℚ))
      (b := (-334227283983/500000000000 : ℚ)) (t := (10416853117139/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_21 :
    Real.log 2 * nodeT 57 * nodeT 21 ≤
      Real.binEntropy (nodeX 57 * nodeX 21 + nodeF 57 * nodeF 21) := by
  have hp : Real.log ((819/1600 : ℚ) : ℝ) ≤ ((-669674824371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((781/1600 : ℚ) : ℝ) ≤ ((-143436751677/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (819/1600 : ℚ)) (a := (-669674824371/1000000000000 : ℚ))
      (b := (-143436751677/200000000000 : ℚ)) (t := (26308810714159/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_22 :
    Real.log 2 * nodeT 57 * nodeT 22 ≤
      Real.binEntropy (nodeX 57 * nodeX 22 + nodeF 57 * nodeF 22) := by
  have hp : Real.log ((2067/4000 : ℚ) : ℝ) ≤ ((-660196080417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1933/4000 : ℚ) : ℝ) ≤ ((-72722116089/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2067/4000 : ℚ)) (a := (-660196080417/1000000000000 : ℚ))
      (b := (-72722116089/100000000000 : ℚ)) (t := (26350944808329/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_23 :
    Real.log 2 * nodeT 57 * nodeT 23 ≤
      Real.binEntropy (nodeX 57 * nodeX 23 + nodeF 57 * nodeF 23) := by
  have hp : Real.log ((1053/2000 : ℚ) : ℝ) ≤ ((-128300789481/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((947/2000 : ℚ) : ℝ) ≤ ((-747603366353/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1053/2000 : ℚ)) (a := (-128300789481/200000000000 : ℚ))
      (b := (-747603366353/1000000000000 : ℚ)) (t := (6606173197461/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_24 :
    Real.log 2 * nodeT 57 * nodeT 24 ≤
      Real.binEntropy (nodeX 57 * nodeX 24 + nodeF 57 * nodeF 24) := by
  have hp : Real.log ((429/800 : ℚ) : ℝ) ≤ ((-19473587773/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371/800 : ℚ) : ℝ) ≤ ((-768409665057/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (429/800 : ℚ)) (a := (-19473587773/31250000000 : ℚ))
      (b := (-768409665057/1000000000000 : ℚ)) (t := (52972288228839/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_25 :
    Real.log 2 * nodeT 57 * nodeT 25 ≤
      Real.binEntropy (nodeX 57 * nodeX 25 + nodeF 57 * nodeF 25) := by
  have hp : Real.log ((273/500 : ℚ) : ℝ) ≤ ((-302568151617/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((227/500 : ℚ) : ℝ) ≤ ((-789658080937/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (273/500 : ℚ)) (a := (-302568151617/500000000000 : ℚ))
      (b := (-789658080937/1000000000000 : ℚ)) (t := (26534395908609/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_26 :
    Real.log 2 * nodeT 57 * nodeT 26 ≤
      Real.binEntropy (nodeX 57 * nodeX 26 + nodeF 57 * nodeF 26) := by
  have hp : Real.log ((2223/4000 : ℚ) : ℝ) ≤ ((-293718363067/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1777/4000 : ℚ) : ℝ) ≤ ((-101420976493/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2223/4000 : ℚ)) (a := (-293718363067/500000000000 : ℚ))
      (b := (-101420976493/125000000000 : ℚ)) (t := (26572481720659/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_27 :
    Real.log 2 * nodeT 57 * nodeT 27 ≤
      Real.binEntropy (nodeX 57 * nodeX 27 + nodeF 57 * nodeF 27) := by
  have hp : Real.log ((897/1600 : ℚ) : ℝ) ≤ ((-289351523083/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((703/1600 : ℚ) : ℝ) ≤ ((-411201008207/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (897/1600 : ℚ)) (a := (-289351523083/500000000000 : ℚ))
      (b := (-411201008207/500000000000 : ℚ)) (t := (53176316321/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_28 :
    Real.log 2 * nodeT 57 * nodeT 28 ≤
      Real.binEntropy (nodeX 57 * nodeX 28 + nodeF 57 * nodeF 28) := by
  have hp : Real.log ((1131/2000 : ℚ) : ℝ) ≤ ((-285022491711/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((869/2000 : ℚ) : ℝ) ≤ ((-833559334273/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1131/2000 : ℚ)) (a := (-285022491711/500000000000 : ℚ))
      (b := (-833559334273/1000000000000 : ℚ)) (t := (26600627934767/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_29 :
    Real.log 2 * nodeT 57 * nodeT 29 ≤
      Real.binEntropy (nodeX 57 * nodeX 29 + nodeF 57 * nodeF 29) := by
  have hp : Real.log ((2301/4000 : ℚ) : ℝ) ≤ ((-552950550063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1699/4000 : ℚ) : ℝ) ≤ ((-856254518427/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2301/4000 : ℚ)) (a := (-552950550063/1000000000000 : ℚ))
      (b := (-856254518427/1000000000000 : ℚ)) (t := (5323986369691/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_30 :
    Real.log 2 * nodeT 57 * nodeT 30 ≤
      Real.binEntropy (nodeX 57 * nodeX 30 + nodeF 57 * nodeF 30) := by
  have hp : Real.log ((117/200 : ℚ) : ℝ) ≤ ((-536143431747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83/200 : ℚ) : ℝ) ≤ ((-219869189687/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/200 : ℚ)) (a := (-536143431747/1000000000000 : ℚ))
      (b := (-219869189687/250000000000 : ℚ)) (t := (26627847305337/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_31 :
    Real.log 2 * nodeT 57 * nodeT 31 ≤
      Real.binEntropy (nodeX 57 * nodeX 31 + nodeF 57 * nodeF 31) := by
  have hp : Real.log ((2379/4000 : ℚ) : ℝ) ≤ ((-129903532449/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1621/4000 : ℚ) : ℝ) ≤ ((-903251118363/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2379/4000 : ℚ)) (a := (-129903532449/250000000000 : ℚ))
      (b := (-903251118363/1000000000000 : ℚ)) (t := (416115461753/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_32 :
    Real.log 2 * nodeT 57 * nodeT 32 ≤
      Real.binEntropy (nodeX 57 * nodeX 32 + nodeF 57 * nodeF 32) := by
  have hp : Real.log ((1209/2000 : ℚ) : ℝ) ≤ ((-125838402231/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((791/2000 : ℚ) : ℝ) ≤ ((-927604491771/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1209/2000 : ℚ)) (a := (-125838402231/250000000000 : ℚ))
      (b := (-927604491771/1000000000000 : ℚ)) (t := (266329023313/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_33 :
    Real.log 2 * nodeT 57 * nodeT 33 ≤
      Real.binEntropy (nodeX 57 * nodeX 33 + nodeF 57 * nodeF 33) := by
  have hp : Real.log ((39/64 : ℚ) : ℝ) ≤ ((-495321437227/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25/64 : ℚ) : ℝ) ≤ ((-117500907311/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/64 : ℚ)) (a := (-495321437227/1000000000000 : ℚ))
      (b := (-117500907311/125000000000 : ℚ)) (t := (26633216605833/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_34 :
    Real.log 2 * nodeT 57 * nodeT 34 ≤
      Real.binEntropy (nodeX 57 * nodeX 34 + nodeF 57 * nodeF 34) := by
  have hp : Real.log ((2457/4000 : ℚ) : ℝ) ≤ ((-487353267577/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1543/4000 : ℚ) : ℝ) ≤ ((-190513157547/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2457/4000 : ℚ)) (a := (-487353267577/1000000000000 : ℚ))
      (b := (-190513157547/200000000000 : ℚ)) (t := (26633365753069/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_35 :
    Real.log 2 * nodeT 57 * nodeT 35 ≤
      Real.binEntropy (nodeX 57 * nodeX 35 + nodeF 57 * nodeF 35) := by
  have hp : Real.log ((78/125 : ℚ) : ℝ) ≤ ((-471604910609/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/125 : ℚ) : ℝ) ≤ ((-978166135589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (78/125 : ℚ)) (a := (-471604910609/1000000000000 : ℚ))
      (b := (-978166135589/1000000000000 : ℚ)) (t := (53266864673313/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_36 :
    Real.log 2 * nodeT 57 * nodeT 36 ≤
      Real.binEntropy (nodeX 57 * nodeX 36 + nodeF 57 * nodeF 36) := by
  have hp : Real.log ((507/800 : ℚ) : ℝ) ≤ ((-456100724073/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((293/800 : ℚ) : ℝ) ≤ ((-1004439118647/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (507/800 : ℚ)) (a := (-456100724073/1000000000000 : ℚ))
      (b := (-1004439118647/1000000000000 : ℚ)) (t := (53266864673313/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_37 :
    Real.log 2 * nodeT 57 * nodeT 37 ≤
      Real.binEntropy (nodeX 57 * nodeX 37 + nodeF 57 * nodeF 37) := by
  have hp : Real.log ((1287/2000 : ℚ) : ℝ) ≤ ((-220416625971/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((713/2000 : ℚ) : ℝ) ≤ ((-257855259781/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1287/2000 : ℚ)) (a := (-220416625971/500000000000 : ℚ))
      (b := (-257855259781/250000000000 : ℚ)) (t := (26633365753069/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_38 :
    Real.log 2 * nodeT 57 * nodeT 38 ≤
      Real.binEntropy (nodeX 57 * nodeX 38 + nodeF 57 * nodeF 38) := by
  have hp : Real.log ((2613/4000 : ℚ) : ℝ) ≤ ((-212897687289/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1387/4000 : ℚ) : ℝ) ≤ ((-132393902473/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2613/4000 : ℚ)) (a := (-212897687289/500000000000 : ℚ))
      (b := (-132393902473/125000000000 : ℚ)) (t := (266329023313/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_39 :
    Real.log 2 * nodeT 57 * nodeT 39 ≤
      Real.binEntropy (nodeX 57 * nodeX 39 + nodeF 57 * nodeF 39) := by
  have hp : Real.log ((1053/1600 : ℚ) : ℝ) ≤ ((-41836039609/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((547/1600 : ℚ) : ℝ) ≤ ((-536655052901/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1053/1600 : ℚ)) (a := (-41836039609/100000000000 : ℚ))
      (b := (-536655052901/500000000000 : ℚ)) (t := (10652931884979/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_40 :
    Real.log 2 * nodeT 57 * nodeT 40 ≤
      Real.binEntropy (nodeX 57 * nodeX 40 + nodeF 57 * nodeF 40) := by
  have hp : Real.log ((663/1000 : ℚ) : ℝ) ≤ ((-410980288793/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((337/1000 : ℚ) : ℝ) ≤ ((-543836174313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (663/1000 : ℚ)) (a := (-410980288793/1000000000000 : ℚ))
      (b := (-543836174313/500000000000 : ℚ)) (t := (416115461753/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_41 :
    Real.log 2 * nodeT 57 * nodeT 41 ≤
      Real.binEntropy (nodeX 57 * nodeX 41 + nodeF 57 * nodeF 41) := by
  have hp : Real.log ((2691/4000 : ℚ) : ℝ) ≤ ((-99095372343/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1309/4000 : ℚ) : ℝ) ≤ ((-1117030874189/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2691/4000 : ℚ)) (a := (-99095372343/250000000000 : ℚ))
      (b := (-1117030874189/1000000000000 : ℚ)) (t := (26627847305337/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_42 :
    Real.log 2 * nodeT 57 * nodeT 42 ≤
      Real.binEntropy (nodeX 57 * nodeX 42 + nodeF 57 * nodeF 42) := by
  have hp : Real.log ((273/400 : ℚ) : ℝ) ≤ ((-4774909399/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((127/400 : ℚ) : ℝ) ≤ ((-573638730323/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (273/400 : ℚ)) (a := (-4774909399/12500000000 : ℚ))
      (b := (-573638730323/500000000000 : ℚ)) (t := (53241925124779/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_43 :
    Real.log 2 * nodeT 57 * nodeT 43 ≤
      Real.binEntropy (nodeX 57 * nodeX 43 + nodeF 57 * nodeF 43) := by
  have hp : Real.log ((2769/4000 : ℚ) : ℝ) ≤ ((-5747001827/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1231/4000 : ℚ) : ℝ) ≤ ((-589233756957/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2769/4000 : ℚ)) (a := (-5747001827/15625000000 : ℚ))
      (b := (-589233756957/500000000000 : ℚ)) (t := (26609097367097/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_44 :
    Real.log 2 * nodeT 57 * nodeT 44 ≤
      Real.binEntropy (nodeX 57 * nodeX 44 + nodeF 57 * nodeF 44) := by
  have hp : Real.log ((351/500 : ℚ) : ℝ) ≤ ((-353821874953/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149/500 : ℚ) : ℝ) ≤ ((-1210661792473/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (351/500 : ℚ)) (a := (-353821874953/1000000000000 : ℚ))
      (b := (-1210661792473/1000000000000 : ℚ)) (t := (53180529730417/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_45 :
    Real.log 2 * nodeT 57 * nodeT 45 ≤
      Real.binEntropy (nodeX 57 * nodeX 45 + nodeF 57 * nodeF 45) := by
  have hp : Real.log ((1131/1600 : ℚ) : ℝ) ≤ ((-86725358027/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((469/1600 : ℚ) : ℝ) ≤ ((-613578069889/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1131/1600 : ℚ)) (a := (-86725358027/250000000000 : ℚ))
      (b := (-613578069889/500000000000 : ℚ)) (t := (415273845207/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_46 :
    Real.log 2 * nodeT 57 * nodeT 46 ≤
      Real.binEntropy (nodeX 57 * nodeX 46 + nodeF 57 * nodeF 46) := by
  have hp : Real.log ((2847/4000 : ℚ) : ℝ) ≤ ((-17001427641/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1153/4000 : ℚ) : ℝ) ≤ ((-1243927119829/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2847/4000 : ℚ)) (a := (-17001427641/50000000000 : ℚ))
      (b := (-1243927119829/1000000000000 : ℚ)) (t := (3320267827649/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_47 :
    Real.log 2 * nodeT 57 * nodeT 47 ≤
      Real.binEntropy (nodeX 57 * nodeX 47 + nodeF 57 * nodeF 47) := by
  have hp : Real.log ((1443/2000 : ℚ) : ℝ) ≤ ((-65284580153/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((557/2000 : ℚ) : ℝ) ≤ ((-1278337219611/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1443/2000 : ℚ)) (a := (-65284580153/200000000000 : ℚ))
      (b := (-1278337219611/1000000000000 : ℚ)) (t := (13261016334041/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_48 :
    Real.log 2 * nodeT 57 * nodeT 48 ≤
      Real.binEntropy (nodeX 57 * nodeX 48 + nodeF 57 * nodeF 48) := by
  have hp : Real.log ((117/160 : ℚ) : ℝ) ≤ ((-312999880433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/160 : ℚ) : ℝ) ≤ ((-1313973699537/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/160 : ℚ)) (a := (-312999880433/1000000000000 : ℚ))
      (b := (-1313973699537/1000000000000 : ℚ)) (t := (10586742472317/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_49 :
    Real.log 2 * nodeT 57 * nodeT 49 ≤
      Real.binEntropy (nodeX 57 * nodeX 49 + nodeF 57 * nodeF 49) := by
  have hp : Real.log ((1209/1600 : ℚ) : ℝ) ≤ ((-28021005761/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391/1600 : ℚ) : ℝ) ≤ ((-1409051348239/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1209/1600 : ℚ)) (a := (-28021005761/100000000000 : ℚ))
      (b := (-1409051348239/1000000000000 : ℚ)) (t := (2623878076017/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_50 :
    Real.log 2 * nodeT 57 * nodeT 50 ≤
      Real.binEntropy (nodeX 57 * nodeX 50 + nodeF 57 * nodeF 50) := by
  have hp : Real.log ((39/50 : ℚ) : ℝ) ≤ ((-49692271859/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11/50 : ℚ) : ℝ) ≤ ((-757063866313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/50 : ℚ)) (a := (-49692271859/200000000000 : ℚ))
      (b := (-757063866313/500000000000 : ℚ)) (t := (51717800173469/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_51 :
    Real.log 2 * nodeT 57 * nodeT 51 ≤
      Real.binEntropy (nodeX 57 * nodeX 51 + nodeF 57 * nodeF 51) := by
  have hp : Real.log ((1287/1600 : ℚ) : ℝ) ≤ ((-54422425157/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((313/1600 : ℚ) : ℝ) ≤ ((-407888929421/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1287/1600 : ℚ)) (a := (-54422425157/250000000000 : ℚ))
      (b := (-407888929421/250000000000 : ℚ)) (t := (12659292463773/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_52 :
    Real.log 2 * nodeT 57 * nodeT 52 ≤
      Real.binEntropy (nodeX 57 * nodeX 52 + nodeF 57 * nodeF 52) := by
  have hp : Real.log ((663/800 : ℚ) : ℝ) ≤ ((-187836737479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((137/800 : ℚ) : ℝ) ≤ ((-441157700459/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (663/800 : ℚ)) (a := (-187836737479/1000000000000 : ℚ))
      (b := (-441157700459/250000000000 : ℚ)) (t := (49168000333561/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_53 :
    Real.log 2 * nodeT 57 * nodeT 53 ≤
      Real.binEntropy (nodeX 57 * nodeX 53 + nodeF 57 * nodeF 53) := by
  have hp : Real.log ((273/320 : ℚ) : ℝ) ≤ ((-31769840121/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/320 : ℚ) : ℝ) ≤ ((-11988583713/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (273/320 : ℚ)) (a := (-31769840121/200000000000 : ℚ))
      (b := (-11988583713/6250000000 : ℚ)) (t := (47211401664721/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_54 :
    Real.log 2 * nodeT 57 * nodeT 54 ≤
      Real.binEntropy (nodeX 57 * nodeX 54 + nodeF 57 * nodeF 54) := by
  have hp : Real.log ((351/400 : ℚ) : ℝ) ≤ ((-130678323639/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/400 : ℚ) : ℝ) ≤ ((-1049822124497/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (351/400 : ℚ)) (a := (-130678323639/1000000000000 : ℚ))
      (b := (-1049822124497/500000000000 : ℚ)) (t := (44613075706243/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_55 :
    Real.log 2 * nodeT 57 * nodeT 55 ≤
      Real.binEntropy (nodeX 57 * nodeX 55 + nodeF 57 * nodeF 55) := by
  have hp : Real.log ((1443/1600 : ℚ) : ℝ) ≤ ((-103279349451/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157/1600 : ℚ) : ℝ) ≤ ((-580378275719/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1443/1600 : ℚ)) (a := (-103279349451/1000000000000 : ℚ))
      (b := (-580378275719/250000000000 : ℚ)) (t := (41108179580487/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_56 :
    Real.log 2 * nodeT 57 * nodeT 56 ≤
      Real.binEntropy (nodeX 57 * nodeX 56 + nodeF 57 * nodeF 56) := by
  have hp : Real.log ((741/800 : ℚ) : ℝ) ≤ ((-2394096949/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((59/800 : ℚ) : ℝ) ≤ ((-2607074283759/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (741/800 : ℚ)) (a := (-2394096949/31250000000 : ℚ))
      (b := (-2607074283759/1000000000000 : ℚ)) (t := (36167389746889/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_57_57 :
    Real.log 2 * nodeT 57 * nodeT 57 ≤
      Real.binEntropy (nodeX 57 * nodeX 57 + nodeF 57 * nodeF 57) := by
  have hp : Real.log ((1521/1600 : ℚ) : ℝ) ≤ ((-10127123193/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79/1600 : ℚ) : ℝ) ≤ ((-3008311055757/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1521/1600 : ℚ)) (a := (-10127123193/200000000000 : ℚ))
      (b := (-3008311055757/1000000000000 : ℚ)) (t := (28373594395969/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_57 (j : ℕ) (hj : j ≤ 57) :
    Real.log 2 * nodeT 57 * nodeT j ≤
      Real.binEntropy (nodeX 57 * nodeX j + nodeF 57 * nodeF j) := by
  interval_cases j
  · exact pair_57_00
  · exact pair_57_01
  · exact pair_57_02
  · exact pair_57_03
  · exact pair_57_04
  · exact pair_57_05
  · exact pair_57_06
  · exact pair_57_07
  · exact pair_57_08
  · exact pair_57_09
  · exact pair_57_10
  · exact pair_57_11
  · exact pair_57_12
  · exact pair_57_13
  · exact pair_57_14
  · exact pair_57_15
  · exact pair_57_16
  · exact pair_57_17
  · exact pair_57_18
  · exact pair_57_19
  · exact pair_57_20
  · exact pair_57_21
  · exact pair_57_22
  · exact pair_57_23
  · exact pair_57_24
  · exact pair_57_25
  · exact pair_57_26
  · exact pair_57_27
  · exact pair_57_28
  · exact pair_57_29
  · exact pair_57_30
  · exact pair_57_31
  · exact pair_57_32
  · exact pair_57_33
  · exact pair_57_34
  · exact pair_57_35
  · exact pair_57_36
  · exact pair_57_37
  · exact pair_57_38
  · exact pair_57_39
  · exact pair_57_40
  · exact pair_57_41
  · exact pair_57_42
  · exact pair_57_43
  · exact pair_57_44
  · exact pair_57_45
  · exact pair_57_46
  · exact pair_57_47
  · exact pair_57_48
  · exact pair_57_49
  · exact pair_57_50
  · exact pair_57_51
  · exact pair_57_52
  · exact pair_57_53
  · exact pair_57_54
  · exact pair_57_55
  · exact pair_57_56
  · exact pair_57_57

end Frankl.Certificate
