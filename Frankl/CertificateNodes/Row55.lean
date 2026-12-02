import Frankl.CertificateNodes.Row53

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_55_00 :
    Real.log 2 * nodeT 55 * nodeT 0 ≤
      Real.binEntropy (nodeX 55 * nodeX 0 + nodeF 55 * nodeF 0) := by
  have h : 0 ≤ nodeX 55 * nodeX 0 + nodeF 55 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 55 * nodeX 0 + nodeF 55 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_55_01 :
    Real.log 2 * nodeT 55 * nodeT 1 ≤
      Real.binEntropy (nodeX 55 * nodeX 1 + nodeF 55 * nodeF 1) := by
  have hp : Real.log ((37/1600 : ℚ) : ℝ) ≤ ((-188342049779/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1563/1600 : ℚ) : ℝ) ≤ ((-23396577803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/1600 : ℚ)) (a := (-188342049779/50000000000 : ℚ))
      (b := (-23396577803/1000000000000 : ℚ)) (t := (227115394029/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_02 :
    Real.log 2 * nodeT 55 * nodeT 2 ≤
      Real.binEntropy (nodeX 55 * nodeX 2 + nodeF 55 * nodeF 2) := by
  have hp : Real.log ((37/800 : ℚ) : ℝ) ≤ ((-153684690751/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((763/800 : ℚ) : ℝ) ≤ ((-2367684819/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/800 : ℚ)) (a := (-153684690751/50000000000 : ℚ))
      (b := (-2367684819/50000000000 : ℚ)) (t := (128487009249/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_03 :
    Real.log 2 * nodeT 55 * nodeT 3 ≤
      Real.binEntropy (nodeX 55 * nodeX 3 + nodeF 55 * nodeF 3) := by
  have hp : Real.log ((111/1600 : ℚ) : ℝ) ≤ ((-83382147091/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1489/1600 : ℚ) : ℝ) ≤ ((-3594943777/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/1600 : ℚ)) (a := (-83382147091/31250000000 : ℚ))
      (b := (-3594943777/50000000000 : ℚ)) (t := (2301938652879/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_04 :
    Real.log 2 * nodeT 55 * nodeT 4 ≤
      Real.binEntropy (nodeX 55 * nodeX 4 + nodeF 55 * nodeF 4) := by
  have hp : Real.log ((37/400 : ℚ) : ℝ) ≤ ((-119027331723/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((363/400 : ℚ) : ℝ) ≤ ((-2426542821/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/400 : ℚ)) (a := (-119027331723/50000000000 : ℚ))
      (b := (-2426542821/25000000000 : ℚ)) (t := (14512024645029/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_05 :
    Real.log 2 * nodeT 55 * nodeT 5 ≤
      Real.binEntropy (nodeX 55 * nodeX 5 + nodeF 55 * nodeF 5) := by
  have hp : Real.log ((37/320 : ℚ) : ℝ) ≤ ((-1078701541573/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((283/320 : ℚ) : ℝ) ≤ ((-122874098147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/320 : ℚ)) (a := (-1078701541573/500000000000 : ℚ))
      (b := (-122874098147/1000000000000 : ℚ)) (t := (2160432388143/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_06 :
    Real.log 2 * nodeT 55 * nodeT 6 ≤
      Real.binEntropy (nodeX 55 * nodeX 6 + nodeF 55 * nodeF 6) := by
  have hp : Real.log ((111/800 : ℚ) : ℝ) ≤ ((-123442595397/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((689/800 : ℚ) : ℝ) ≤ ((-149370456651/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/800 : ℚ)) (a := (-123442595397/62500000000 : ℚ))
      (b := (-149370456651/1000000000000 : ℚ)) (t := (9927533450583/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_07 :
    Real.log 2 * nodeT 55 * nodeT 7 ≤
      Real.binEntropy (nodeX 55 * nodeX 7 + nodeF 55 * nodeF 7) := by
  have hp : Real.log ((259/1600 : ℚ) : ℝ) ≤ ((-72837233861/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1341/1600 : ℚ) : ℝ) ≤ ((-176588024943/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/1600 : ℚ)) (a := (-72837233861/40000000000 : ℚ))
      (b := (-176588024943/1000000000000 : ℚ)) (t := (22246573710051/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_08 :
    Real.log 2 * nodeT 55 * nodeT 8 ≤
      Real.binEntropy (nodeX 55 * nodeX 8 + nodeF 55 * nodeF 8) := by
  have hp : Real.log ((37/200 : ℚ) : ℝ) ≤ ((-16873994539/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((163/200 : ℚ) : ℝ) ≤ ((-102283582869/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/200 : ℚ)) (a := (-16873994539/10000000000 : ℚ))
      (b := (-102283582869/500000000000 : ℚ)) (t := (24378706388727/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_09 :
    Real.log 2 * nodeT 55 * nodeT 9 ≤
      Real.binEntropy (nodeX 55 * nodeX 9 + nodeF 55 * nodeF 9) := by
  have hp : Real.log ((333/1600 : ℚ) : ℝ) ≤ ((-392404104561/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1267/1600 : ℚ) : ℝ) ≤ ((-233351727903/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333/1600 : ℚ)) (a := (-392404104561/250000000000 : ℚ))
      (b := (-233351727903/1000000000000 : ℚ)) (t := (52314571268181/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_10 :
    Real.log 2 * nodeT 55 * nodeT 10 ≤
      Real.binEntropy (nodeX 55 * nodeX 10 + nodeF 55 * nodeF 10) := by
  have hp : Real.log ((37/160 : ℚ) : ℝ) ≤ ((-732127951293/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123/160 : ℚ) : ℝ) ≤ ((-131494729929/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/160 : ℚ)) (a := (-732127951293/500000000000 : ℚ))
      (b := (-131494729929/500000000000 : ℚ)) (t := (27788176976517/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_11 :
    Real.log 2 * nodeT 55 * nodeT 11 ≤
      Real.binEntropy (nodeX 55 * nodeX 11 + nodeF 55 * nodeF 11) := by
  have hp : Real.log ((407/1600 : ℚ) : ℝ) ≤ ((-684472861391/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1193/1600 : ℚ) : ℝ) ≤ ((-146766243063/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (407/1600 : ℚ)) (a := (-684472861391/500000000000 : ℚ))
      (b := (-146766243063/500000000000 : ℚ)) (t := (58565990209023/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_12 :
    Real.log 2 * nodeT 55 * nodeT 12 ≤
      Real.binEntropy (nodeX 55 * nodeX 12 + nodeF 55 * nodeF 12) := by
  have hp : Real.log ((111/400 : ℚ) : ℝ) ≤ ((-20030224153/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((289/400 : ℚ) : ℝ) ≤ ((-20314866187/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/400 : ℚ)) (a := (-20030224153/15625000000 : ℚ))
      (b := (-20314866187/62500000000 : ℚ)) (t := (61302194733573/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_13 :
    Real.log 2 * nodeT 55 * nodeT 13 ≤
      Real.binEntropy (nodeX 55 * nodeX 13 + nodeF 55 * nodeF 13) := by
  have hp : Real.log ((481/1600 : ℚ) : ℝ) ≤ ((-1201891638119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1119/1600 : ℚ) : ℝ) ≤ ((-44696024989/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (481/1600 : ℚ)) (a := (-1201891638119/1000000000000 : ℚ))
      (b := (-44696024989/125000000000 : ℚ)) (t := (31900131707733/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_14 :
    Real.log 2 * nodeT 55 * nodeT 14 ≤
      Real.binEntropy (nodeX 55 * nodeX 14 + nodeF 55 * nodeF 14) := by
  have hp : Real.log ((259/800 : ℚ) : ℝ) ≤ ((-225556733193/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((541/800 : ℚ) : ℝ) ≤ ((-195596224409/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/800 : ℚ)) (a := (-225556733193/200000000000 : ℚ))
      (b := (-195596224409/500000000000 : ℚ)) (t := (33036426396171/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_15 :
    Real.log 2 * nodeT 55 * nodeT 15 ≤
      Real.binEntropy (nodeX 55 * nodeX 15 + nodeF 55 * nodeF 15) := by
  have hp : Real.log ((111/320 : ℚ) : ℝ) ≤ ((-529395397239/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((209/320 : ℚ) : ℝ) ≤ ((-17039469753/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/320 : ℚ)) (a := (-529395397239/500000000000 : ℚ))
      (b := (-17039469753/40000000000 : ℚ)) (t := (68130520268769/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_16 :
    Real.log 2 * nodeT 55 * nodeT 16 ≤
      Real.binEntropy (nodeX 55 * nodeX 16 + nodeF 55 * nodeF 16) := by
  have hp : Real.log ((37/100 : ℚ) : ℝ) ≤ ((-49712613667/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63/100 : ℚ) : ℝ) ≤ ((-462035459593/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/100 : ℚ)) (a := (-49712613667/50000000000 : ℚ))
      (b := (-462035459593/1000000000000 : ℚ)) (t := (13996425084219/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_17 :
    Real.log 2 * nodeT 55 * nodeT 17 ≤
      Real.binEntropy (nodeX 55 * nodeX 17 + nodeF 55 * nodeF 17) := by
  have hp : Real.log ((629/1600 : ℚ) : ℝ) ≤ ((-233406912881/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((971/1600 : ℚ) : ℝ) ≤ ((-499432439933/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (629/1600 : ℚ)) (a := (-233406912881/250000000000 : ℚ))
      (b := (-499432439933/1000000000000 : ℚ)) (t := (71635146410889/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_18 :
    Real.log 2 * nodeT 55 * nodeT 18 ≤
      Real.binEntropy (nodeX 55 * nodeX 18 + nodeF 55 * nodeF 18) := by
  have hp : Real.log ((333/800 : ℚ) : ℝ) ≤ ((-219117309421/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((467/800 : ℚ) : ℝ) ≤ ((-134570617499/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333/800 : ℚ)) (a := (-219117309421/250000000000 : ℚ))
      (b := (-134570617499/250000000000 : ℚ)) (t := (18273964371291/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_19 :
    Real.log 2 * nodeT 55 * nodeT 19 ≤
      Real.binEntropy (nodeX 55 * nodeX 19 + nodeF 55 * nodeF 19) := by
  have hp : Real.log ((703/1600 : ℚ) : ℝ) ≤ ((-411201008207/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((897/1600 : ℚ) : ℝ) ≤ ((-289351523083/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (703/1600 : ℚ)) (a := (-411201008207/500000000000 : ℚ))
      (b := (-289351523083/500000000000 : ℚ)) (t := (14873909012721/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_20 :
    Real.log 2 * nodeT 55 * nodeT 20 ≤
      Real.binEntropy (nodeX 55 * nodeX 20 + nodeF 55 * nodeF 20) := by
  have hp : Real.log ((37/80 : ℚ) : ℝ) ≤ ((-385554361013/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/80 : ℚ) : ℝ) ≤ ((-620826518977/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/80 : ℚ)) (a := (-385554361013/500000000000 : ℚ))
      (b := (-620826518977/1000000000000 : ℚ)) (t := (15092126243397/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_21 :
    Real.log 2 * nodeT 55 * nodeT 21 ≤
      Real.binEntropy (nodeX 55 * nodeX 21 + nodeF 55 * nodeF 21) := by
  have hp : Real.log ((777/1600 : ℚ) : ℝ) ≤ ((-722318557857/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((823/1600 : ℚ) : ℝ) ≤ ((-664802707547/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (777/1600 : ℚ)) (a := (-722318557857/1000000000000 : ℚ))
      (b := (-664802707547/1000000000000 : ℚ)) (t := (38116683430857/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_22 :
    Real.log 2 * nodeT 55 * nodeT 22 ≤
      Real.binEntropy (nodeX 55 * nodeX 22 + nodeF 55 * nodeF 22) := by
  have hp : Real.log ((1961/4000 : ℚ) : ℝ) ≤ ((-356419906951/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2039/4000 : ℚ) : ℝ) ≤ ((-168458717381/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1961/4000 : ℚ)) (a := (-356419906951/500000000000 : ℚ))
      (b := (-168458717381/250000000000 : ℚ)) (t := (38177728072767/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_23 :
    Real.log 2 * nodeT 55 * nodeT 23 ≤
      Real.binEntropy (nodeX 55 * nodeX 23 + nodeF 55 * nodeF 23) := by
  have hp : Real.log ((999/2000 : ℚ) : ℝ) ≤ ((-69414768089/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1001/2000 : ℚ) : ℝ) ≤ ((-692147680223/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (999/2000 : ℚ)) (a := (-69414768089/100000000000 : ℚ))
      (b := (-692147680223/1000000000000 : ℚ)) (t := (9571143872403/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_24 :
    Real.log 2 * nodeT 55 * nodeT 24 ≤
      Real.binEntropy (nodeX 55 * nodeX 24 + nodeF 55 * nodeF 24) := by
  have hp : Real.log ((407/800 : ℚ) : ℝ) ≤ ((-337899271111/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((393/800 : ℚ) : ℝ) ≤ ((-142160423159/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (407/800 : ℚ)) (a := (-337899271111/500000000000 : ℚ))
      (b := (-142160423159/200000000000 : ℚ)) (t := (76747214572497/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_25 :
    Real.log 2 * nodeT 55 * nodeT 25 ≤
      Real.binEntropy (nodeX 55 * nodeX 25 + nodeF 55 * nodeF 25) := by
  have hp : Real.log ((259/500 : ℚ) : ℝ) ≤ ((-657780036719/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((241/500 : ℚ) : ℝ) ≤ ((-2850824863/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/500 : ℚ)) (a := (-657780036719/1000000000000 : ℚ))
      (b := (-2850824863/3906250000 : ℚ)) (t := (38443515363207/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_26 :
    Real.log 2 * nodeT 55 * nodeT 26 ≤
      Real.binEntropy (nodeX 55 * nodeX 26 + nodeF 55 * nodeF 26) := by
  have hp : Real.log ((2109/4000 : ℚ) : ℝ) ≤ ((-32004022981/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1891/4000 : ℚ) : ℝ) ≤ ((-9364857143/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2109/4000 : ℚ)) (a := (-32004022981/50000000000 : ℚ))
      (b := (-9364857143/12500000000 : ℚ)) (t := (38498694780357/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_27 :
    Real.log 2 * nodeT 55 * nodeT 27 ≤
      Real.binEntropy (nodeX 55 * nodeX 27 + nodeF 55 * nodeF 27) := by
  have hp : Real.log ((851/1600 : ℚ) : ℝ) ≤ ((-631346779651/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((749/1600 : ℚ) : ℝ) ≤ ((-759019924707/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (851/1600 : ℚ)) (a := (-631346779651/1000000000000 : ℚ))
      (b := (-759019924707/1000000000000 : ℚ)) (t := (77042814183/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_28 :
    Real.log 2 * nodeT 55 * nodeT 28 ≤
      Real.binEntropy (nodeX 55 * nodeX 28 + nodeF 55 * nodeF 28) := by
  have hp : Real.log ((1073/2000 : ℚ) : ℝ) ≤ ((-155672179227/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((927/2000 : ℚ) : ℝ) ≤ ((-768948893973/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1073/2000 : ℚ)) (a := (-155672179227/250000000000 : ℚ))
      (b := (-768948893973/1000000000000 : ℚ)) (t := (38539473527241/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_29 :
    Real.log 2 * nodeT 55 * nodeT 29 ≤
      Real.binEntropy (nodeX 55 * nodeX 29 + nodeF 55 * nodeF 29) := by
  have hp : Real.log ((2183/4000 : ℚ) : ℝ) ≤ ((-605594283549/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1817/4000 : ℚ) : ℝ) ≤ ((-394553785851/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2183/4000 : ℚ)) (a := (-605594283549/1000000000000 : ℚ))
      (b := (-394553785851/500000000000 : ℚ)) (t := (7713488277693/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_30 :
    Real.log 2 * nodeT 55 * nodeT 30 ≤
      Real.binEntropy (nodeX 55 * nodeX 30 + nodeF 55 * nodeF 30) := by
  have hp : Real.log ((111/200 : ℚ) : ℝ) ≤ ((-36799197827/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((89/200 : ℚ) : ℝ) ≤ ((-202420249203/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/200 : ℚ)) (a := (-36799197827/62500000000 : ℚ))
      (b := (-202420249203/250000000000 : ℚ)) (t := (38578909446351/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_31 :
    Real.log 2 * nodeT 55 * nodeT 31 ≤
      Real.binEntropy (nodeX 55 * nodeX 31 + nodeF 55 * nodeF 31) := by
  have hp : Real.log ((2257/4000 : ℚ) : ℝ) ≤ ((-572257863281/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1743/4000 : ℚ) : ℝ) ≤ ((-830686594579/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2257/4000 : ℚ)) (a := (-572257863281/1000000000000 : ℚ))
      (b := (-830686594579/1000000000000 : ℚ)) (t := (602875648719/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_32 :
    Real.log 2 * nodeT 55 * nodeT 32 ≤
      Real.binEntropy (nodeX 55 * nodeX 32 + nodeF 55 * nodeF 32) := by
  have hp : Real.log ((1147/2000 : ℚ) : ℝ) ≤ ((-555997342409/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((853/2000 : ℚ) : ℝ) ≤ ((-852142912047/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1147/2000 : ℚ)) (a := (-555997342409/1000000000000 : ℚ))
      (b := (-852142912047/1000000000000 : ℚ)) (t := (385862332599/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_33 :
    Real.log 2 * nodeT 55 * nodeT 33 ≤
      Real.binEntropy (nodeX 55 * nodeX 33 + nodeF 55 * nodeF 33) := by
  have hp : Real.log ((37/64 : ℚ) : ℝ) ≤ ((-68495646339/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27/64 : ℚ) : ℝ) ≤ ((-107880777169/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/64 : ℚ)) (a := (-68495646339/125000000000 : ℚ))
      (b := (-107880777169/125000000000 : ℚ)) (t := (38586688586559/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_34 :
    Real.log 2 * nodeT 55 * nodeT 34 ≤
      Real.binEntropy (nodeX 55 * nodeX 34 + nodeF 55 * nodeF 34) := by
  have hp : Real.log ((2331/4000 : ℚ) : ℝ) ≤ ((-539997001063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1669/4000 : ℚ) : ℝ) ≤ ((-874069716437/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2331/4000 : ℚ)) (a := (-539997001063/1000000000000 : ℚ))
      (b := (-874069716437/1000000000000 : ℚ)) (t := (38586904673787/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_35 :
    Real.log 2 * nodeT 55 * nodeT 35 ≤
      Real.binEntropy (nodeX 55 * nodeX 35 + nodeF 55 * nodeF 35) := by
  have hp : Real.log ((74/125 : ℚ) : ℝ) ≤ ((-104849728819/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51/125 : ℚ) : ℝ) ≤ ((-448244052287/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (74/125 : ℚ)) (a := (-104849728819/200000000000 : ℚ))
      (b := (-448244052287/500000000000 : ℚ)) (t := (77174002282599/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_36 :
    Real.log 2 * nodeT 55 * nodeT 36 ≤
      Real.binEntropy (nodeX 55 * nodeX 36 + nodeF 55 * nodeF 36) := by
  have hp : Real.log ((481/800 : ℚ) : ℝ) ≤ ((-508744457559/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((319/800 : ℚ) : ℝ) ≤ ((-11492757811/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (481/800 : ℚ)) (a := (-508744457559/1000000000000 : ℚ))
      (b := (-11492757811/12500000000 : ℚ)) (t := (77174002282599/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_37 :
    Real.log 2 * nodeT 55 * nodeT 37 ≤
      Real.binEntropy (nodeX 55 * nodeX 37 + nodeF 55 * nodeF 37) := by
  have hp : Real.log ((1221/2000 : ℚ) : ℝ) ≤ ((-123369246357/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((779/2000 : ℚ) : ℝ) ≤ ((-235722853417/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1221/2000 : ℚ)) (a := (-123369246357/250000000000 : ℚ))
      (b := (-235722853417/250000000000 : ℚ)) (t := (38586904673787/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_38 :
    Real.log 2 * nodeT 55 * nodeT 38 ≤
      Real.binEntropy (nodeX 55 * nodeX 38 + nodeF 55 * nodeF 38) := by
  have hp : Real.log ((2479/4000 : ℚ) : ℝ) ≤ ((-478439108063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1521/4000 : ℚ) : ℝ) ≤ ((-966926347839/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2479/4000 : ℚ)) (a := (-478439108063/1000000000000 : ℚ))
      (b := (-966926347839/1000000000000 : ℚ)) (t := (385862332599/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_39 :
    Real.log 2 * nodeT 55 * nodeT 39 ≤
      Real.binEntropy (nodeX 55 * nodeX 39 + nodeF 55 * nodeF 39) := by
  have hp : Real.log ((999/1600 : ℚ) : ℝ) ≤ ((-58875516197/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((601/1600 : ℚ) : ℝ) ≤ ((-979163973689/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (999/1600 : ℚ)) (a := (-58875516197/125000000000 : ℚ))
      (b := (-979163973689/1000000000000 : ℚ)) (t := (15434161455717/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_40 :
    Real.log 2 * nodeT 55 * nodeT 40 ≤
      Real.binEntropy (nodeX 55 * nodeX 40 + nodeF 55 * nodeF 40) := by
  have hp : Real.log ((629/1000 : ℚ) : ℝ) ≤ ((-231812011139/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371/1000 : ℚ) : ℝ) ≤ ((-991553216371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (629/1000 : ℚ)) (a := (-231812011139/500000000000 : ℚ))
      (b := (-991553216371/1000000000000 : ℚ)) (t := (602875648719/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_41 :
    Real.log 2 * nodeT 55 * nodeT 41 ≤
      Real.binEntropy (nodeX 55 * nodeX 41 + nodeF 55 * nodeF 41) := by
  have hp : Real.log ((2553/4000 : ℚ) : ℝ) ≤ ((-449025222857/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1447/4000 : ℚ) : ℝ) ≤ ((-1016801913467/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2553/4000 : ℚ)) (a := (-449025222857/1000000000000 : ℚ))
      (b := (-1016801913467/1000000000000 : ℚ)) (t := (38578909446351/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_42 :
    Real.log 2 * nodeT 55 * nodeT 42 ≤
      Real.binEntropy (nodeX 55 * nodeX 42 + nodeF 55 * nodeF 42) := by
  have hp : Real.log ((259/400 : ℚ) : ℝ) ≤ ((-86927297081/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((141/400 : ℚ) : ℝ) ≤ ((-521352328363/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/400 : ℚ)) (a := (-86927297081/200000000000 : ℚ))
      (b := (-521352328363/500000000000 : ℚ)) (t := (77137869411117/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_43 :
    Real.log 2 * nodeT 55 * nodeT 43 ≤
      Real.binEntropy (nodeX 55 * nodeX 43 + nodeF 55 * nodeF 43) := by
  have hp : Real.log ((2627/4000 : ℚ) : ℝ) ≤ ((-420451850413/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1373/4000 : ℚ) : ℝ) ≤ ((-1069296234331/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2627/4000 : ℚ)) (a := (-420451850413/1000000000000 : ℚ))
      (b := (-1069296234331/1000000000000 : ℚ)) (t := (38551744194831/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_44 :
    Real.log 2 * nodeT 55 * nodeT 44 ≤
      Real.binEntropy (nodeX 55 * nodeX 44 + nodeF 55 * nodeF 44) := by
  have hp : Real.log ((333/500 : ℚ) : ℝ) ≤ ((-203232804219/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167/500 : ℚ) : ℝ) ≤ ((-548307143001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333/500 : ℚ)) (a := (-203232804219/500000000000 : ℚ))
      (b := (-548307143001/500000000000 : ℚ)) (t := (77048918647191/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_45 :
    Real.log 2 * nodeT 55 * nodeT 45 ≤
      Real.binEntropy (nodeX 55 * nodeX 45 + nodeF 55 * nodeF 45) := by
  have hp : Real.log ((1073/1600 : ℚ) : ℝ) ≤ ((-199772582797/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((527/1600 : ℚ) : ℝ) ≤ ((-1110558359683/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1073/1600 : ℚ)) (a := (-199772582797/500000000000 : ℚ))
      (b := (-1110558359683/1000000000000 : ℚ)) (t := (601656299361/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_46 :
    Real.log 2 * nodeT 55 * nodeT 46 ≤
      Real.binEntropy (nodeX 55 * nodeX 46 + nodeF 55 * nodeF 46) := by
  have hp : Real.log ((2701/4000 : ℚ) : ℝ) ≤ ((-196336143153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1299/4000 : ℚ) : ℝ) ≤ ((-281174905857/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2701/4000 : ℚ)) (a := (-196336143153/500000000000 : ℚ))
      (b := (-281174905857/250000000000 : ℚ)) (t := (4810464413127/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_47 :
    Real.log 2 * nodeT 55 * nodeT 47 ≤
      Real.binEntropy (nodeX 55 * nodeX 47 + nodeF 55 * nodeF 47) := by
  have hp : Real.log ((1369/2000 : ℚ) : ℝ) ≤ ((-1516266537/4000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((631/2000 : ℚ) : ℝ) ≤ ((-1153596596997/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1369/2000 : ℚ)) (a := (-1516266537/4000000000 : ℚ))
      (b := (-1153596596997/1000000000000 : ℚ)) (t := (19212801637743/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_48 :
    Real.log 2 * nodeT 55 * nodeT 48 ≤
      Real.binEntropy (nodeX 55 * nodeX 48 + nodeF 55 * nodeF 48) := by
  have hp : Real.log ((111/160 : ℚ) : ℝ) ≤ ((-182821806959/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/160 : ℚ) : ℝ) ≤ ((-3697979741/3125000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (111/160 : ℚ)) (a := (-182821806959/500000000000 : ℚ))
      (b := (-3697979741/3125000000 : ℚ)) (t := (15338265030891/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_49 :
    Real.log 2 * nodeT 55 * nodeT 49 ≤
      Real.binEntropy (nodeX 55 * nodeX 49 + nodeF 55 * nodeF 49) := by
  have hp : Real.log ((1147/1600 : ℚ) : ℝ) ≤ ((-66570758219/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((453/1600 : ℚ) : ℝ) ≤ ((-1261866782741/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1147/1600 : ℚ)) (a := (-66570758219/200000000000 : ℚ))
      (b := (-1261866782741/1000000000000 : ℚ)) (t := (3801522275991/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_50 :
    Real.log 2 * nodeT 55 * nodeT 50 ≤
      Real.binEntropy (nodeX 55 * nodeX 50 + nodeF 55 * nodeF 50) := by
  have hp : Real.log ((37/50 : ℚ) : ℝ) ≤ ((-15055254639/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/50 : ℚ) : ℝ) ≤ ((-1347073647963/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (37/50 : ℚ)) (a := (-15055254639/50000000000 : ℚ))
      (b := (-1347073647963/1000000000000 : ℚ)) (t := (74929689462987/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_51 :
    Real.log 2 * nodeT 55 * nodeT 51 ≤
      Real.binEntropy (nodeX 55 * nodeX 51 + nodeF 55 * nodeF 51) := by
  have hp : Real.log ((1221/1600 : ℚ) : ℝ) ≤ ((-135166717057/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((379/1600 : ℚ) : ℝ) ≤ ((-720111351571/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1221/1600 : ℚ)) (a := (-135166717057/500000000000 : ℚ))
      (b := (-720111351571/500000000000 : ℚ)) (t := (18341013151179/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_52 :
    Real.log 2 * nodeT 55 * nodeT 52 ≤
      Real.binEntropy (nodeX 55 * nodeX 52 + nodeF 55 * nodeF 52) := by
  have hp : Real.log ((629/800 : ℚ) : ℝ) ≤ ((-60120117741/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((171/800 : ℚ) : ℝ) ≤ ((-771474085581/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (629/800 : ℚ)) (a := (-60120117741/250000000000 : ℚ))
      (b := (-771474085581/500000000000 : ℚ)) (t := (71235493082703/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_53 :
    Real.log 2 * nodeT 55 * nodeT 53 ≤
      Real.binEntropy (nodeX 55 * nodeX 53 + nodeF 55 * nodeF 53) := by
  have hp : Real.log ((259/320 : ℚ) : ℝ) ≤ ((-211492934091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61/320 : ℚ) : ℝ) ≤ ((-1657447131617/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/320 : ℚ)) (a := (-211492934091/1000000000000 : ℚ))
      (b := (-1657447131617/1000000000000 : ℚ)) (t := (68400737347383/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_54 :
    Real.log 2 * nodeT 55 * nodeT 54 ≤
      Real.binEntropy (nodeX 55 * nodeX 54 + nodeF 55 * nodeF 54) := by
  have hp : Real.log ((333/400 : ℚ) : ℝ) ≤ ((-45830514281/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67/400 : ℚ) : ℝ) ≤ ((-893385963857/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333/400 : ℚ)) (a := (-45830514281/250000000000 : ℚ))
      (b := (-893385963857/500000000000 : ℚ)) (t := (64636235443989/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_55_55 :
    Real.log 2 * nodeT 55 * nodeT 55 ≤
      Real.binEntropy (nodeX 55 * nodeX 55 + nodeF 55 * nodeF 55) := by
  have hp : Real.log ((1369/1600 : ℚ) : ℝ) ≤ ((-19490385367/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((231/1600 : ℚ) : ℝ) ≤ ((-1935341197703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1369/1600 : ℚ)) (a := (-19490385367/125000000000 : ℚ))
      (b := (-1935341197703/1000000000000 : ℚ)) (t := (59558278194801/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_55 (j : ℕ) (hj : j ≤ 55) :
    Real.log 2 * nodeT 55 * nodeT j ≤
      Real.binEntropy (nodeX 55 * nodeX j + nodeF 55 * nodeF j) := by
  interval_cases j
  · exact pair_55_00
  · exact pair_55_01
  · exact pair_55_02
  · exact pair_55_03
  · exact pair_55_04
  · exact pair_55_05
  · exact pair_55_06
  · exact pair_55_07
  · exact pair_55_08
  · exact pair_55_09
  · exact pair_55_10
  · exact pair_55_11
  · exact pair_55_12
  · exact pair_55_13
  · exact pair_55_14
  · exact pair_55_15
  · exact pair_55_16
  · exact pair_55_17
  · exact pair_55_18
  · exact pair_55_19
  · exact pair_55_20
  · exact pair_55_21
  · exact pair_55_22
  · exact pair_55_23
  · exact pair_55_24
  · exact pair_55_25
  · exact pair_55_26
  · exact pair_55_27
  · exact pair_55_28
  · exact pair_55_29
  · exact pair_55_30
  · exact pair_55_31
  · exact pair_55_32
  · exact pair_55_33
  · exact pair_55_34
  · exact pair_55_35
  · exact pair_55_36
  · exact pair_55_37
  · exact pair_55_38
  · exact pair_55_39
  · exact pair_55_40
  · exact pair_55_41
  · exact pair_55_42
  · exact pair_55_43
  · exact pair_55_44
  · exact pair_55_45
  · exact pair_55_46
  · exact pair_55_47
  · exact pair_55_48
  · exact pair_55_49
  · exact pair_55_50
  · exact pair_55_51
  · exact pair_55_52
  · exact pair_55_53
  · exact pair_55_54
  · exact pair_55_55

end Frankl.Certificate
