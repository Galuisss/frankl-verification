import Frankl.CertificateNodes.Row47

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_49_00 :
    Real.log 2 * nodeT 49 * nodeT 0 ≤
      Real.binEntropy (nodeX 49 * nodeX 0 + nodeF 49 * nodeF 0) := by
  have h : 0 ≤ nodeX 49 * nodeX 0 + nodeF 49 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 49 * nodeX 0 + nodeF 49 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_49_01 :
    Real.log 2 * nodeT 49 * nodeT 1 ≤
      Real.binEntropy (nodeX 49 * nodeX 1 + nodeF 49 * nodeF 1) := by
  have hp : Real.log ((3877157/200000000 : ℚ) : ℝ) ≤ ((-3943215213447/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((196122843/200000000 : ℚ) : ℝ) ≤ ((-489403841/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/200000000 : ℚ)) (a := (-3943215213447/1000000000000 : ℚ))
      (b := (-489403841/25000000000 : ℚ)) (t := (14496460539/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_02 :
    Real.log 2 * nodeT 49 * nodeT 2 ≤
      Real.binEntropy (nodeX 49 * nodeX 2 + nodeF 49 * nodeF 2) := by
  have hp : Real.log ((3877157/100000000 : ℚ) : ℝ) ≤ ((-3250068032887/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((96122843/100000000 : ℚ) : ℝ) ≤ ((-19771598971/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/100000000 : ℚ)) (a := (-3250068032887/1000000000000 : ℚ))
      (b := (-19771598971/500000000000 : ℚ)) (t := (8201147559/39062500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_03 :
    Real.log 2 * nodeT 49 * nodeT 3 ≤
      Real.binEntropy (nodeX 49 * nodeX 3 + nodeF 49 * nodeF 3) := by
  have hp : Real.log ((11631471/200000000 : ℚ) : ℝ) ≤ ((-2844602924779/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((188368529/200000000 : ℚ) : ℝ) ≤ ((-1497926547/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11631471/200000000 : ℚ)) (a := (-2844602924779/1000000000000 : ℚ))
      (b := (-1497926547/25000000000 : ℚ)) (t := (146929550889/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_04 :
    Real.log 2 * nodeT 49 * nodeT 4 ≤
      Real.binEntropy (nodeX 49 * nodeX 4 + nodeF 49 * nodeF 4) := by
  have hp : Real.log ((3877157/50000000 : ℚ) : ℝ) ≤ ((-2556920852327/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((46122843/50000000 : ℚ) : ℝ) ≤ ((-16142933677/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/50000000 : ℚ)) (a := (-2556920852327/1000000000000 : ℚ))
      (b := (-16142933677/200000000000 : ℚ)) (t := (926282401539/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_05 :
    Real.log 2 * nodeT 49 * nodeT 5 ≤
      Real.binEntropy (nodeX 49 * nodeX 5 + nodeF 49 * nodeF 5) := by
  have hp : Real.log ((3877157/40000000 : ℚ) : ℝ) ≤ ((-2333777301013/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((36122843/40000000 : ℚ) : ℝ) ≤ ((-101954018803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/40000000 : ℚ)) (a := (-2333777301013/1000000000000 : ℚ))
      (b := (-101954018803/1000000000000 : ℚ)) (t := (137897402313/312500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_06 :
    Real.log 2 * nodeT 49 * nodeT 6 ≤
      Real.binEntropy (nodeX 49 * nodeX 6 + nodeF 49 * nodeF 6) := by
  have hp : Real.log ((11631471/100000000 : ℚ) : ℝ) ≤ ((-2151455744219/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((88368529/100000000 : ℚ) : ℝ) ≤ ((-61827143257/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11631471/100000000 : ℚ)) (a := (-2151455744219/1000000000000 : ℚ))
      (b := (-61827143257/500000000000 : ℚ)) (t := (633660688353/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_07 :
    Real.log 2 * nodeT 49 * nodeT 7 ≤
      Real.binEntropy (nodeX 49 * nodeX 7 + nodeF 49 * nodeF 7) := by
  have hp : Real.log ((27140099/200000000 : ℚ) : ℝ) ≤ ((-249663133049/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((172859901/200000000 : ℚ) : ℝ) ≤ ((-72917960469/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27140099/200000000 : ℚ)) (a := (-249663133049/125000000000 : ℚ))
      (b := (-72917960469/500000000000 : ℚ)) (t := (1419967938741/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_08 :
    Real.log 2 * nodeT 49 * nodeT 8 ≤
      Real.binEntropy (nodeX 49 * nodeX 8 + nodeF 49 * nodeF 8) := by
  have hp : Real.log ((3877157/25000000 : ℚ) : ℝ) ≤ ((-232971708971/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21122843/25000000 : ℚ) : ℝ) ≤ ((-10532547709/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/25000000 : ℚ)) (a := (-232971708971/125000000000 : ℚ))
      (b := (-10532547709/62500000000 : ℚ)) (t := (1556059009857/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_09 :
    Real.log 2 * nodeT 49 * nodeT 9 ≤
      Real.binEntropy (nodeX 49 * nodeX 9 + nodeF 49 * nodeF 9) := by
  have hp : Real.log ((34894413/200000000 : ℚ) : ℝ) ≤ ((-1745990636111/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((165105587/200000000 : ℚ) : ℝ) ≤ ((-95866088047/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (34894413/200000000 : ℚ)) (a := (-1745990636111/1000000000000 : ℚ))
      (b := (-95866088047/500000000000 : ℚ)) (t := (3339166511571/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_10 :
    Real.log 2 * nodeT 49 * nodeT 10 ≤
      Real.binEntropy (nodeX 49 * nodeX 10 + nodeF 49 * nodeF 10) := by
  have hp : Real.log ((3877157/20000000 : ℚ) : ℝ) ≤ ((-1640630120453/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16122843/20000000 : ℚ) : ℝ) ≤ ((-107747593629/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/20000000 : ℚ)) (a := (-1640630120453/1000000000000 : ℚ))
      (b := (-107747593629/500000000000 : ℚ)) (t := (1773680787747/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_11 :
    Real.log 2 * nodeT 49 * nodeT 11 ≤
      Real.binEntropy (nodeX 49 * nodeX 11 + nodeF 49 * nodeF 11) := by
  have hp : Real.log ((42648727/200000000 : ℚ) : ℝ) ≤ ((-1545319940649/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157351273/200000000 : ℚ) : ℝ) ≤ ((-119918326411/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (42648727/200000000 : ℚ)) (a := (-1545319940649/1000000000000 : ℚ))
      (b := (-119918326411/500000000000 : ℚ)) (t := (3738185910393/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_12 :
    Real.log 2 * nodeT 49 * nodeT 12 ≤
      Real.binEntropy (nodeX 49 * nodeX 12 + nodeF 49 * nodeF 12) := by
  have hp : Real.log ((11631471/50000000 : ℚ) : ℝ) ≤ ((-1458308563659/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((38368529/50000000 : ℚ) : ℝ) ≤ ((-264785439143/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11631471/50000000 : ℚ)) (a := (-1458308563659/1000000000000 : ℚ))
      (b := (-264785439143/1000000000000 : ℚ)) (t := (3912834049443/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_13 :
    Real.log 2 * nodeT 49 * nodeT 13 ≤
      Real.binEntropy (nodeX 49 * nodeX 13 + nodeF 49 * nodeF 13) := by
  have hp : Real.log ((50403041/200000000 : ℚ) : ℝ) ≤ ((-689132927993/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149596959/200000000 : ℚ) : ℝ) ≤ ((-290372628751/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50403041/200000000 : ℚ)) (a := (-689132927993/500000000000 : ℚ))
      (b := (-290372628751/1000000000000 : ℚ)) (t := (2036141154003/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_14 :
    Real.log 2 * nodeT 49 * nodeT 14 ≤
      Real.binEntropy (nodeX 49 * nodeX 14 + nodeF 49 * nodeF 14) := by
  have hp : Real.log ((27140099/100000000 : ℚ) : ℝ) ≤ ((-163019735479/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((72859901/100000000 : ℚ) : ℝ) ≤ ((-12665270127/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27140099/100000000 : ℚ)) (a := (-163019735479/125000000000 : ℚ))
      (b := (-12665270127/40000000000 : ℚ)) (t := (2108669267661/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_15 :
    Real.log 2 * nodeT 49 * nodeT 15 ≤
      Real.binEntropy (nodeX 49 * nodeX 15 + nodeF 49 * nodeF 15) := by
  have hp : Real.log ((11631471/40000000 : ℚ) : ℝ) ≤ ((-247033002469/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((28368529/40000000 : ℚ) : ℝ) ≤ ((-17179952859/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11631471/40000000 : ℚ)) (a := (-247033002469/200000000000 : ℚ))
      (b := (-17179952859/50000000000 : ℚ)) (t := (4348676595879/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_16 :
    Real.log 2 * nodeT 49 * nodeT 16 ≤
      Real.binEntropy (nodeX 49 * nodeX 16 + nodeF 49 * nodeF 16) := by
  have hp : Real.log ((3877157/12500000 : ℚ) : ℝ) ≤ ((-146328311401/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8622843/12500000 : ℚ) : ℝ) ≤ ((-371313799621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/12500000 : ℚ)) (a := (-146328311401/125000000000 : ℚ))
      (b := (-371313799621/1000000000000 : ℚ)) (t := (893372396829/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_17 :
    Real.log 2 * nodeT 49 * nodeT 17 ≤
      Real.binEntropy (nodeX 49 * nodeX 17 + nodeF 49 * nodeF 17) := by
  have hp : Real.log ((65911669/200000000 : ℚ) : ℝ) ≤ ((-1110001869391/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((134088331/200000000 : ℚ) : ℝ) ≤ ((-199909298597/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (65911669/200000000 : ℚ)) (a := (-1110001869391/1000000000000 : ℚ))
      (b := (-199909298597/500000000000 : ℚ)) (t := (4572372020799/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_18 :
    Real.log 2 * nodeT 49 * nodeT 18 ≤
      Real.binEntropy (nodeX 49 * nodeX 18 + nodeF 49 * nodeF 18) := by
  have hp : Real.log ((34894413/100000000 : ℚ) : ℝ) ≤ ((-1052843455551/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((65105587/100000000 : ℚ) : ℝ) ≤ ((-5364497733/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (34894413/100000000 : ℚ)) (a := (-1052843455551/1000000000000 : ℚ))
      (b := (-5364497733/12500000000 : ℚ)) (t := (1166401795581/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_19 :
    Real.log 2 * nodeT 49 * nodeT 19 ≤
      Real.binEntropy (nodeX 49 * nodeX 19 + nodeF 49 * nodeF 19) := by
  have hp : Real.log ((73665983/200000000 : ℚ) : ℝ) ≤ ((-998776234281/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((126334017/200000000 : ℚ) : ℝ) ≤ ((-91877607707/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (73665983/200000000 : ℚ)) (a := (-998776234281/1000000000000 : ℚ))
      (b := (-91877607707/200000000000 : ℚ)) (t := (949380978711/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_20 :
    Real.log 2 * nodeT 49 * nodeT 20 ≤
      Real.binEntropy (nodeX 49 * nodeX 20 + nodeF 49 * nodeF 20) := by
  have hp : Real.log ((3877157/10000000 : ℚ) : ℝ) ≤ ((-947482939893/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6122843/10000000 : ℚ) : ℝ) ≤ ((-490558561849/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3877157/10000000 : ℚ)) (a := (-947482939893/1000000000000 : ℚ))
      (b := (-490558561849/1000000000000 : ℚ)) (t := (963309481827/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_21 :
    Real.log 2 * nodeT 49 * nodeT 21 ≤
      Real.binEntropy (nodeX 49 * nodeX 21 + nodeF 49 * nodeF 21) := by
  have hp : Real.log ((81415983/200000000 : ℚ) : ℝ) ≤ ((-898745761459/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((118584017/200000000 : ℚ) : ℝ) ≤ ((-20907826119/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81415983/200000000 : ℚ)) (a := (-898745761459/1000000000000 : ℚ))
      (b := (-20907826119/40000000000 : ℚ)) (t := (2432935026687/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_22 :
    Real.log 2 * nodeT 49 * nodeT 22 ≤
      Real.binEntropy (nodeX 49 * nodeX 22 + nodeF 49 * nodeF 22) := by
  have hp : Real.log ((205476379/500000000 : ℚ) : ℝ) ≤ ((-111159626891/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((294523621/500000000 : ℚ) : ℝ) ≤ ((-529248891413/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (205476379/500000000 : ℚ)) (a := (-111159626891/125000000000 : ℚ))
      (b := (-529248891413/1000000000000 : ℚ)) (t := (2436831421497/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_23 :
    Real.log 2 * nodeT 49 * nodeT 23 ≤
      Real.binEntropy (nodeX 49 * nodeX 23 + nodeF 49 * nodeF 23) := by
  have hp : Real.log ((104674611/250000000 : ℚ) : ℝ) ≤ ((-34824172889/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((145325389/250000000 : ℚ) : ℝ) ≤ ((-135621406879/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (104674611/250000000 : ℚ)) (a := (-34824172889/40000000000 : ℚ))
      (b := (-135621406879/250000000000 : ℚ)) (t := (610912835973/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_24 :
    Real.log 2 * nodeT 49 * nodeT 24 ≤
      Real.binEntropy (nodeX 49 * nodeX 24 + nodeF 49 * nodeF 24) := by
  have hp : Real.log ((42644413/100000000 : ℚ) : ℝ) ≤ ((-852273917111/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((57355587/100000000 : ℚ) : ℝ) ≤ ((-555899927799/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (42644413/100000000 : ℚ)) (a := (-852273917111/1000000000000 : ℚ))
      (b := (-555899927799/1000000000000 : ℚ)) (t := (4898668239927/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_25 :
    Real.log 2 * nodeT 49 * nodeT 25 ≤
      Real.binEntropy (nodeX 49 * nodeX 25 + nodeF 49 * nodeF 25) := by
  have hp : Real.log ((54273727/125000000 : ℚ) : ℝ) ≤ ((-834273476439/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70726273/125000000 : ℚ) : ℝ) ≤ ((-28474831049/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (54273727/125000000 : ℚ)) (a := (-834273476439/1000000000000 : ℚ))
      (b := (-28474831049/50000000000 : ℚ)) (t := (2453796255537/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_26 :
    Real.log 2 * nodeT 49 * nodeT 26 ≤
      Real.binEntropy (nodeX 49 * nodeX 26 + nodeF 49 * nodeF 26) := by
  have hp : Real.log ((220967751/500000000 : ℚ) : ℝ) ≤ ((-408295665313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((279032249/500000000 : ℚ) : ℝ) ≤ ((-583280735463/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (220967751/500000000 : ℚ)) (a := (-408295665313/500000000000 : ℚ))
      (b := (-583280735463/1000000000000 : ℚ)) (t := (2457318281187/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_27 :
    Real.log 2 * nodeT 49 * nodeT 27 ≤
      Real.binEntropy (nodeX 49 * nodeX 27 + nodeF 49 * nodeF 27) := by
  have hp : Real.log ((89161669/200000000 : ℚ) : ℝ) ≤ ((-161573227809/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((110838331/200000000 : ℚ) : ℝ) ≤ ((-147561176101/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (89161669/200000000 : ℚ)) (a := (-161573227809/200000000000 : ℚ))
      (b := (-147561176101/250000000000 : ℚ)) (t := (4917535953/5000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_28 :
    Real.log 2 * nodeT 49 * nodeT 28 ≤
      Real.binEntropy (nodeX 49 * nodeX 28 + nodeF 49 * nodeF 28) := by
  have hp : Real.log ((112420297/250000000 : ℚ) : ℝ) ≤ ((-79921641841/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((137579703/250000000 : ℚ) : ℝ) ≤ ((-597257510507/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (112420297/250000000 : ℚ)) (a := (-79921641841/100000000000 : ℚ))
      (b := (-597257510507/1000000000000 : ℚ)) (t := (2459921132031/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_29 :
    Real.log 2 * nodeT 49 * nodeT 29 ≤
      Real.binEntropy (nodeX 49 * nodeX 29 + nodeF 49 * nodeF 29) := by
  have hp : Real.log ((228713437/500000000 : ℚ) : ℝ) ≤ ((-78213824529/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((271286563/500000000 : ℚ) : ℝ) ≤ ((-305716204089/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (228713437/500000000 : ℚ)) (a := (-78213824529/100000000000 : ℚ))
      (b := (-305716204089/500000000000 : ℚ)) (t := (492341256363/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_30 :
    Real.log 2 * nodeT 49 * nodeT 30 ≤
      Real.binEntropy (nodeX 49 * nodeX 30 + nodeF 49 * nodeF 30) := by
  have hp : Real.log ((23258411115807/50000000000000 : ℚ) : ℝ) ≤ ((-95669521299/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26741588884193/50000000000000 : ℚ) : ℝ) ≤ ((-625803015763/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23258411115807/50000000000000 : ℚ)) (a := (-95669521299/125000000000 : ℚ))
      (b := (-625803015763/1000000000000 : ℚ)) (t := (2462438272041/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_31 :
    Real.log 2 * nodeT 49 * nodeT 31 ≤
      Real.binEntropy (nodeX 49 * nodeX 31 + nodeF 49 * nodeF 31) := by
  have hp : Real.log ((23645431010747/50000000000000 : ℚ) : ℝ) ≤ ((-149770620217/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26354568989253/50000000000000 : ℚ) : ℝ) ≤ ((-160095337323/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23645431010747/50000000000000 : ℚ)) (a := (-149770620217/200000000000 : ℚ))
      (b := (-160095337323/250000000000 : ℚ)) (t := (38480716329/39062500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_32 :
    Real.log 2 * nodeT 49 * nodeT 32 ≤
      Real.binEntropy (nodeX 49 * nodeX 32 + nodeF 49 * nodeF 32) := by
  have hp : Real.log ((6008112726961/12500000000000 : ℚ) : ℝ) ≤ ((-732617967209/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6491887273039/12500000000000 : ℚ) : ℝ) ≤ ((-10237114981/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6008112726961/12500000000000 : ℚ)) (a := (-732617967209/1000000000000 : ℚ))
      (b := (-10237114981/15625000000 : ℚ)) (t := (24629057409/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_33 :
    Real.log 2 * nodeT 49 * nodeT 33 ≤
      Real.binEntropy (nodeX 49 * nodeX 33 + nodeF 49 * nodeF 33) := by
  have hp : Real.log ((24225960857471/50000000000000 : ℚ) : ℝ) ≤ ((-144919636911/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25774039142529/50000000000000 : ℚ) : ℝ) ≤ ((-662655254877/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24225960857471/50000000000000 : ℚ)) (a := (-144919636911/200000000000 : ℚ))
      (b := (-662655254877/1000000000000 : ℚ)) (t := (2462934803769/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_34 :
    Real.log 2 * nodeT 49 * nodeT 34 ≤
      Real.binEntropy (nodeX 49 * nodeX 34 + nodeF 49 * nodeF 34) := by
  have hp : Real.log ((24419470804941/50000000000000 : ℚ) : ℝ) ≤ ((-44790137971/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25580529195059/50000000000000 : ℚ) : ℝ) ≤ ((-167547880411/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24419470804941/50000000000000 : ℚ)) (a := (-44790137971/62500000000 : ℚ))
      (b := (-167547880411/250000000000 : ℚ)) (t := (2462948596317/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_35 :
    Real.log 2 * nodeT 49 * nodeT 35 ≤
      Real.binEntropy (nodeX 49 * nodeX 35 + nodeF 49 * nodeF 35) := by
  have hp : Real.log ((12403245351019/25000000000000 : ℚ) : ℝ) ≤ ((-700917664641/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12596754648981/25000000000000 : ℚ) : ℝ) ≤ ((-5483492893/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12403245351019/25000000000000 : ℚ)) (a := (-700917664641/1000000000000 : ℚ))
      (b := (-5483492893/8000000000 : ℚ)) (t := (4925909507409/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_36 :
    Real.log 2 * nodeT 49 * nodeT 36 ≤
      Real.binEntropy (nodeX 49 * nodeX 36 + nodeF 49 * nodeF 36) := by
  have hp : Real.log ((12596755298489/25000000000000 : ℚ) : ℝ) ≤ ((-685436560063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12403244701511/25000000000000 : ℚ) : ℝ) ≤ ((-700917717007/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12596755298489/25000000000000 : ℚ)) (a := (-685436560063/1000000000000 : ℚ))
      (b := (-700917717007/1000000000000 : ℚ)) (t := (4925909507409/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_37 :
    Real.log 2 * nodeT 49 * nodeT 37 ≤
      Real.binEntropy (nodeX 49 * nodeX 37 + nodeF 49 * nodeF 37) := by
  have hp : Real.log ((1023221219763/2000000000000 : ℚ) : ℝ) ≤ ((-335095735431/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((976778780237/2000000000000 : ℚ) : ℝ) ≤ ((-179160565183/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1023221219763/2000000000000 : ℚ)) (a := (-335095735431/500000000000 : ℚ))
      (b := (-179160565183/250000000000 : ℚ)) (t := (2462948596317/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_38 :
    Real.log 2 * nodeT 49 * nodeT 38 ≤
      Real.binEntropy (nodeX 49 * nodeX 38 + nodeF 49 * nodeF 38) := by
  have hp : Real.log ((6491887597793/12500000000000 : ℚ) : ℝ) ≤ ((-655175308759/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6008112402207/12500000000000 : ℚ) : ℝ) ≤ ((-366309010631/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6491887597793/12500000000000 : ℚ)) (a := (-655175308759/1000000000000 : ℚ))
      (b := (-366309010631/500000000000 : ℚ)) (t := (24629057409/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_39 :
    Real.log 2 * nodeT 49 * nodeT 39 ≤
      Real.binEntropy (nodeX 49 * nodeX 39 + nodeF 49 * nodeF 39) := by
  have hp : Real.log ((13080530169321/25000000000000 : ℚ) : ℝ) ≤ ((-323875473417/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11919469830679/25000000000000 : ℚ) : ℝ) ≤ ((-740702641509/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13080530169321/25000000000000 : ℚ)) (a := (-323875473417/500000000000 : ℚ))
      (b := (-740702641509/1000000000000 : ℚ)) (t := (985141114947/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_40 :
    Real.log 2 * nodeT 49 * nodeT 40 ≤
      Real.binEntropy (nodeX 49 * nodeX 40 + nodeF 49 * nodeF 40) := by
  have hp : Real.log ((26354570288269/50000000000000 : ℚ) : ℝ) ≤ ((-320190650001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23645429711731/50000000000000 : ℚ) : ℝ) ≤ ((-748853156023/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26354570288269/50000000000000 : ℚ)) (a := (-320190650001/500000000000 : ℚ))
      (b := (-748853156023/1000000000000 : ℚ)) (t := (38480716329/39062500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_41 :
    Real.log 2 * nodeT 49 * nodeT 41 ≤
      Real.binEntropy (nodeX 49 * nodeX 41 + nodeF 49 * nodeF 41) := by
  have hp : Real.log ((26741590183209/50000000000000 : ℚ) : ℝ) ≤ ((-625802967187/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23258409816791/50000000000000 : ℚ) : ℝ) ≤ ((-765356226243/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26741590183209/50000000000000 : ℚ)) (a := (-625802967187/1000000000000 : ℚ))
      (b := (-765356226243/1000000000000 : ℚ)) (t := (2462438272041/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_42 :
    Real.log 2 * nodeT 49 * nodeT 42 ≤
      Real.binEntropy (nodeX 49 * nodeX 42 + nodeF 49 * nodeF 42) := by
  have hp : Real.log ((13564305040153/25000000000000 : ℚ) : ℝ) ≤ ((-305717055951/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11435694959847/25000000000000 : ℚ) : ℝ) ≤ ((-195534056109/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13564305040153/25000000000000 : ℚ)) (a := (-305717055951/500000000000 : ℚ))
      (b := (-195534056109/250000000000 : ℚ)) (t := (4923603196347/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_43 :
    Real.log 2 * nodeT 49 * nodeT 43 ≤
      Real.binEntropy (nodeX 49 * nodeX 43 + nodeF 49 * nodeF 43) := by
  have hp : Real.log ((27515629977403/50000000000000 : ℚ) : ℝ) ≤ ((-298634399697/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22484370022597/50000000000000 : ℚ) : ℝ) ≤ ((-799202603269/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27515629977403/50000000000000 : ℚ)) (a := (-298634399697/500000000000 : ℚ))
      (b := (-799202603269/1000000000000 : ℚ)) (t := (2460704351721/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_44 :
    Real.log 2 * nodeT 49 * nodeT 44 ≤
      Real.binEntropy (nodeX 49 * nodeX 44 + nodeF 49 * nodeF 44) := by
  have hp : Real.log ((55805299749/100000000000 : ℚ) : ℝ) ≤ ((-583301343527/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((44194700251/100000000000 : ℚ) : ℝ) ≤ ((-408282653957/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (55805299749/100000000000 : ℚ)) (a := (-583301343527/1000000000000 : ℚ))
      (b := (-408282653957/500000000000 : ℚ)) (t := (4917925592481/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_45 :
    Real.log 2 * nodeT 49 * nodeT 45 ≤
      Real.binEntropy (nodeX 49 * nodeX 45 + nodeF 49 * nodeF 45) := by
  have hp : Real.log ((2809615982197/5000000000000 : ℚ) : ℝ) ≤ ((-144097524891/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2190384017803/5000000000000 : ℚ) : ℝ) ≤ ((-825361033379/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2809615982197/5000000000000 : ℚ)) (a := (-144097524891/250000000000 : ℚ))
      (b := (-825361033379/1000000000000 : ℚ)) (t := (38402886951/39062500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_46 :
    Real.log 2 * nodeT 49 * nodeT 46 ≤
      Real.binEntropy (nodeX 49 * nodeX 46 + nodeF 49 * nodeF 46) := by
  have hp : Real.log ((176810436059/312500000000 : ℚ) : ℝ) ≤ ((-142381573307/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((135689563941/312500000000 : ℚ) : ℝ) ≤ ((-417117405331/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (176810436059/312500000000 : ℚ)) (a := (-142381573307/250000000000 : ℚ))
      (b := (-417117405331/500000000000 : ℚ)) (t := (307045270257/312500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_47 :
    Real.log 2 * nodeT 49 * nodeT 47 ≤
      Real.binEntropy (nodeX 49 * nodeX 47 + nodeF 49 * nodeF 47) := by
  have hp : Real.log ((28676689666537/50000000000000 : ℚ) : ℝ) ≤ ((-555938419419/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21323310333463/50000000000000 : ℚ) : ℝ) ≤ ((-106527768657/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28676689666537/50000000000000 : ℚ)) (a := (-555938419419/1000000000000 : ℚ))
      (b := (-106527768657/125000000000 : ℚ)) (t := (1226326475913/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_48 :
    Real.log 2 * nodeT 49 * nodeT 48 ≤
      Real.binEntropy (nodeX 49 * nodeX 48 + nodeF 49 * nodeF 48) := by
  have hp : Real.log ((14531854781817/25000000000000 : ℚ) : ℝ) ≤ ((-542532703549/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10468145218183/25000000000000 : ℚ) : ℝ) ≤ ((-27204342741/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14531854781817/25000000000000 : ℚ)) (a := (-542532703549/1000000000000 : ℚ))
      (b := (-27204342741/31250000000 : ℚ)) (t := (979020179181/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_49_49 :
    Real.log 2 * nodeT 49 * nodeT 49 ≤
      Real.binEntropy (nodeX 49 * nodeX 49 + nodeF 49 * nodeF 49) := by
  have hp : Real.log ((15015629652649/25000000000000 : ℚ) : ℝ) ≤ ((-2548920947/5000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9984370347351/25000000000000 : ℚ) : ℝ) ≤ ((-5736593249/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (15015629652649/25000000000000 : ℚ)) (a := (-2548920947/5000000000 : ℚ))
      (b := (-5736593249/6250000000 : ℚ)) (t := (242645893281/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_49 (j : ℕ) (hj : j ≤ 49) :
    Real.log 2 * nodeT 49 * nodeT j ≤
      Real.binEntropy (nodeX 49 * nodeX j + nodeF 49 * nodeF j) := by
  interval_cases j
  · exact pair_49_00
  · exact pair_49_01
  · exact pair_49_02
  · exact pair_49_03
  · exact pair_49_04
  · exact pair_49_05
  · exact pair_49_06
  · exact pair_49_07
  · exact pair_49_08
  · exact pair_49_09
  · exact pair_49_10
  · exact pair_49_11
  · exact pair_49_12
  · exact pair_49_13
  · exact pair_49_14
  · exact pair_49_15
  · exact pair_49_16
  · exact pair_49_17
  · exact pair_49_18
  · exact pair_49_19
  · exact pair_49_20
  · exact pair_49_21
  · exact pair_49_22
  · exact pair_49_23
  · exact pair_49_24
  · exact pair_49_25
  · exact pair_49_26
  · exact pair_49_27
  · exact pair_49_28
  · exact pair_49_29
  · exact pair_49_30
  · exact pair_49_31
  · exact pair_49_32
  · exact pair_49_33
  · exact pair_49_34
  · exact pair_49_35
  · exact pair_49_36
  · exact pair_49_37
  · exact pair_49_38
  · exact pair_49_39
  · exact pair_49_40
  · exact pair_49_41
  · exact pair_49_42
  · exact pair_49_43
  · exact pair_49_44
  · exact pair_49_45
  · exact pair_49_46
  · exact pair_49_47
  · exact pair_49_48
  · exact pair_49_49

end Frankl.Certificate
