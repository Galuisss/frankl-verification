import Frankl.CertificateNodes.Row44

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_46_00 :
    Real.log 2 * nodeT 46 * nodeT 0 ≤
      Real.binEntropy (nodeX 46 * nodeX 0 + nodeF 46 * nodeF 0) := by
  have h : 0 ≤ nodeX 46 * nodeX 0 + nodeF 46 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 46 * nodeX 0 + nodeF 46 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_46_01 :
    Real.log 2 * nodeT 46 * nodeT 1 ≤
      Real.binEntropy (nodeX 46 * nodeX 1 + nodeF 46 * nodeF 1) := by
  have hp : Real.log ((6489/312500 : ℚ) : ℝ) ≤ ((-1937248016767/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((306011/312500 : ℚ) : ℝ) ≤ ((-10491710077/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/312500 : ℚ)) (a := (-1937248016767/500000000000 : ℚ))
      (b := (-10491710077/500000000000 : ℚ)) (t := (18343890283/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_02 :
    Real.log 2 * nodeT 46 * nodeT 2 ≤
      Real.binEntropy (nodeX 46 * nodeX 2 + nodeF 46 * nodeF 2) := by
  have hp : Real.log ((6489/156250 : ℚ) : ℝ) ≤ ((-1590674426487/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149761/156250 : ℚ) : ℝ) ≤ ((-10604149639/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/156250 : ℚ)) (a := (-1590674426487/500000000000 : ℚ))
      (b := (-10604149639/250000000000 : ℚ)) (t := (10377771223/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_03 :
    Real.log 2 * nodeT 46 * nodeT 3 ≤
      Real.binEntropy (nodeX 46 * nodeX 3 + nodeF 46 * nodeF 3) := by
  have hp : Real.log ((19467/312500 : ℚ) : ℝ) ≤ ((-1387941872433/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((293033/312500 : ℚ) : ℝ) ≤ ((-4019952407/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19467/312500 : ℚ)) (a := (-1387941872433/500000000000 : ℚ))
      (b := (-4019952407/62500000000 : ℚ)) (t := (185925354233/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_04 :
    Real.log 2 * nodeT 46 * nodeT 4 ≤
      Real.binEntropy (nodeX 46 * nodeX 4 + nodeF 46 * nodeF 4) := by
  have hp : Real.log ((6489/78125 : ℚ) : ℝ) ≤ ((-1244100836207/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71636/78125 : ℚ) : ℝ) ≤ ((-86712367149/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/78125 : ℚ)) (a := (-1244100836207/500000000000 : ℚ))
      (b := (-86712367149/1000000000000 : ℚ)) (t := (1172122167283/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_05 :
    Real.log 2 * nodeT 46 * nodeT 5 ≤
      Real.binEntropy (nodeX 46 * nodeX 5 + nodeF 46 * nodeF 5) := by
  have hp : Real.log ((6489/62500 : ℚ) : ℝ) ≤ ((-22650581211/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((56011/62500 : ℚ) : ℝ) ≤ ((-54809228361/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/62500 : ℚ)) (a := (-22650581211/10000000000 : ℚ))
      (b := (-54809228361/500000000000 : ℚ)) (t := (174496030361/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_06 :
    Real.log 2 * nodeT 46 * nodeT 6 ≤
      Real.binEntropy (nodeX 46 * nodeX 6 + nodeF 46 * nodeF 6) := by
  have hp : Real.log ((19467/156250 : ℚ) : ℝ) ≤ ((-1041368282153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((136783/156250 : ℚ) : ℝ) ≤ ((-16632695019/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19467/156250 : ℚ)) (a := (-1041368282153/500000000000 : ℚ))
      (b := (-16632695019/125000000000 : ℚ)) (t := (801837256241/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_07 :
    Real.log 2 * nodeT 46 * nodeT 7 ≤
      Real.binEntropy (nodeX 46 * nodeX 7 + nodeF 46 * nodeF 7) := by
  have hp : Real.log ((45423/312500 : ℚ) : ℝ) ≤ ((-1928585884479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((267077/312500 : ℚ) : ℝ) ≤ ((-39266865709/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (45423/312500 : ℚ)) (a := (-1928585884479/1000000000000 : ℚ))
      (b := (-39266865709/250000000000 : ℚ)) (t := (1796834199877/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_08 :
    Real.log 2 * nodeT 46 * nodeT 8 ≤
      Real.binEntropy (nodeX 46 * nodeX 8 + nodeF 46 * nodeF 8) := by
  have hp : Real.log ((12978/78125 : ℚ) : ℝ) ≤ ((-897527245927/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((65147/78125 : ℚ) : ℝ) ≤ ((-58132433/320000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12978/78125 : ℚ)) (a := (-897527245927/500000000000 : ℚ))
      (b := (-58132433/320000000 : ℚ)) (t := (1969044490129/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_09 :
    Real.log 2 * nodeT 46 * nodeT 9 ≤
      Real.binEntropy (nodeX 46 * nodeX 9 + nodeF 46 * nodeF 9) := by
  have hp : Real.log ((58401/312500 : ℚ) : ℝ) ≤ ((-838635728099/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((254099/312500 : ℚ) : ℝ) ≤ ((-206880514313/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58401/312500 : ℚ)) (a := (-838635728099/500000000000 : ℚ))
      (b := (-206880514313/1000000000000 : ℚ)) (t := (4225397224387/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_10 :
    Real.log 2 * nodeT 46 * nodeT 10 ≤
      Real.binEntropy (nodeX 46 * nodeX 10 + nodeF 46 * nodeF 10) := by
  have hp : Real.log ((6489/31250 : ℚ) : ℝ) ≤ ((-78595547027/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24761/31250 : ℚ) : ℝ) ≤ ((-14546846341/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/31250 : ℚ)) (a := (-78595547027/50000000000 : ℚ))
      (b := (-14546846341/62500000000 : ℚ)) (t := (2244424125459/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_11 :
    Real.log 2 * nodeT 46 * nodeT 11 ≤
      Real.binEntropy (nodeX 46 * nodeX 11 + nodeF 46 * nodeF 11) := by
  have hp : Real.log ((71379/312500 : ℚ) : ℝ) ≤ ((-46143773773/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((241121/312500 : ℚ) : ℝ) ≤ ((-259305586991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (71379/312500 : ℚ)) (a := (-46143773773/31250000000 : ℚ))
      (b := (-259305586991/1000000000000 : ℚ)) (t := (4730318274121/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_12 :
    Real.log 2 * nodeT 46 * nodeT 12 ≤
      Real.binEntropy (nodeX 46 * nodeX 12 + nodeF 46 * nodeF 12) := by
  have hp : Real.log ((19467/78125 : ℚ) : ℝ) ≤ ((-694794691873/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((58658/78125 : ℚ) : ℝ) ≤ ((-71646534967/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19467/78125 : ℚ)) (a := (-694794691873/500000000000 : ℚ))
      (b := (-71646534967/250000000000 : ℚ)) (t := (4951318861971/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_13 :
    Real.log 2 * nodeT 46 * nodeT 13 ≤
      Real.binEntropy (nodeX 46 * nodeX 13 + nodeF 46 * nodeF 13) := by
  have hp : Real.log ((84357/312500 : ℚ) : ℝ) ≤ ((-163693334509/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((228143/312500 : ℚ) : ℝ) ≤ ((-314631843839/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (84357/312500 : ℚ)) (a := (-163693334509/125000000000 : ℚ))
      (b := (-314631843839/1000000000000 : ℚ)) (t := (2576542724291/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_14 :
    Real.log 2 * nodeT 46 * nodeT 14 ≤
      Real.binEntropy (nodeX 46 * nodeX 14 + nodeF 46 * nodeF 14) := by
  have hp : Real.log ((45423/156250 : ℚ) : ℝ) ≤ ((-1235438703919/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((110827/156250 : ℚ) : ℝ) ≤ ((-13739474467/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (45423/156250 : ℚ)) (a := (-1235438703919/1000000000000 : ℚ))
      (b := (-13739474467/40000000000 : ℚ)) (t := (2668320145117/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_15 :
    Real.log 2 * nodeT 46 * nodeT 15 ≤
      Real.binEntropy (nodeX 46 * nodeX 15 + nodeF 46 * nodeF 15) := by
  have hp : Real.log ((19467/62500 : ℚ) : ℝ) ≤ ((-72902864527/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43033/62500 : ℚ) : ℝ) ≤ ((-186599646759/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19467/62500 : ℚ)) (a := (-72902864527/62500000000 : ℚ))
      (b := (-186599646759/500000000000 : ℚ)) (t := (5502836098263/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_16 :
    Real.log 2 * nodeT 46 * nodeT 16 ≤
      Real.binEntropy (nodeX 46 * nodeX 16 + nodeF 46 * nodeF 16) := by
  have hp : Real.log ((25956/78125 : ℚ) : ℝ) ≤ ((-550953655647/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((52169/78125 : ℚ) : ℝ) ≤ ((-403821659307/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25956/78125 : ℚ)) (a := (-550953655647/500000000000 : ℚ))
      (b := (-403821659307/1000000000000 : ℚ)) (t := (1130477690413/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_17 :
    Real.log 2 * nodeT 46 * nodeT 17 ≤
      Real.binEntropy (nodeX 46 * nodeX 17 + nodeF 46 * nodeF 17) := by
  have hp : Real.log ((110313/312500 : ℚ) : ℝ) ≤ ((-520641344739/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((202187/312500 : ℚ) : ℝ) ≤ ((-435411457433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (110313/312500 : ℚ)) (a := (-520641344739/500000000000 : ℚ))
      (b := (-435411457433/1000000000000 : ℚ)) (t := (5785901355503/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_18 :
    Real.log 2 * nodeT 46 * nodeT 18 ≤
      Real.binEntropy (nodeX 46 * nodeX 18 + nodeF 46 * nodeF 18) := by
  have hp : Real.log ((58401/156250 : ℚ) : ℝ) ≤ ((-492062137819/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97849/156250 : ℚ) : ℝ) ≤ ((-468031814547/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58401/156250 : ℚ)) (a := (-492062137819/500000000000 : ℚ))
      (b := (-468031814547/1000000000000 : ℚ)) (t := (1475970393357/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_19 :
    Real.log 2 * nodeT 46 * nodeT 19 ≤
      Real.binEntropy (nodeX 46 * nodeX 19 + nodeF 46 * nodeF 19) := by
  have hp : Real.log ((123291/312500 : ℚ) : ℝ) ≤ ((-930057054367/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((189209/312500 : ℚ) : ℝ) ≤ ((-31359515311/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (123291/312500 : ℚ)) (a := (-930057054367/1000000000000 : ℚ))
      (b := (-31359515311/62500000000 : ℚ)) (t := (1201351216967/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_20 :
    Real.log 2 * nodeT 46 * nodeT 20 ≤
      Real.binEntropy (nodeX 46 * nodeX 20 + nodeF 46 * nodeF 20) := by
  have hp : Real.log ((6489/15625 : ℚ) : ℝ) ≤ ((-43938187999/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9136/15625 : ℚ) : ℝ) ≤ ((-107329908541/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6489/15625 : ℚ)) (a := (-43938187999/50000000000 : ℚ))
      (b := (-107329908541/200000000000 : ℚ)) (t := (1218976411219/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_21 :
    Real.log 2 * nodeT 46 * nodeT 21 ≤
      Real.binEntropy (nodeX 46 * nodeX 21 + nodeF 46 * nodeF 21) := by
  have hp : Real.log ((538789/1250000 : ℚ) : ℝ) ≤ ((-105196850213/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((711211/1250000 : ℚ) : ℝ) ≤ ((-140982419849/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (538789/1250000 : ℚ)) (a := (-105196850213/125000000000 : ℚ))
      (b := (-140982419849/250000000000 : ℚ)) (t := (3078647582639/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_22 :
    Real.log 2 * nodeT 46 * nodeT 22 ≤
      Real.binEntropy (nodeX 46 * nodeX 22 + nodeF 46 * nodeF 22) := by
  have hp : Real.log ((1356807/3125000 : ℚ) : ℝ) ≤ ((-166860027589/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1768193/3125000 : ℚ) : ℝ) ≤ ((-569476162031/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1356807/3125000 : ℚ)) (a := (-166860027589/200000000000 : ℚ))
      (b := (-569476162031/1000000000000 : ℚ)) (t := (3083578099209/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_23 :
    Real.log 2 * nodeT 46 * nodeT 23 ≤
      Real.binEntropy (nodeX 46 * nodeX 23 + nodeF 46 * nodeF 23) := by
  have hp : Real.log ((344119/781250 : ℚ) : ℝ) ≤ ((-819907673261/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((437131/781250 : ℚ) : ℝ) ≤ ((-580662279707/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (344119/781250 : ℚ)) (a := (-819907673261/1000000000000 : ℚ))
      (b := (-580662279707/1000000000000 : ℚ)) (t := (773052015381/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_24 :
    Real.log 2 * nodeT 46 * nodeT 24 ≤
      Real.binEntropy (nodeX 46 * nodeX 24 + nodeF 46 * nodeF 24) := by
  have hp : Real.log ((279229/625000 : ℚ) : ℝ) ≤ ((-201429854011/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((345771/625000 : ℚ) : ℝ) ≤ ((-118394988701/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (279229/625000 : ℚ)) (a := (-201429854011/250000000000 : ℚ))
      (b := (-118394988701/200000000000 : ℚ)) (t := (6198798146919/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_25 :
    Real.log 2 * nodeT 46 * nodeT 25 ≤
      Real.binEntropy (nodeX 46 * nodeX 25 + nodeF 46 * nodeF 25) := by
  have hp : Real.log ((707907/1562500 : ℚ) : ℝ) ≤ ((-791729652473/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((854593/1562500 : ℚ) : ℝ) ≤ ((-603417049397/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (707907/1562500 : ℚ)) (a := (-791729652473/1000000000000 : ℚ))
      (b := (-603417049397/1000000000000 : ℚ)) (t := (3105045481089/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_26 :
    Real.log 2 * nodeT 46 * nodeT 26 ≤
      Real.binEntropy (nodeX 46 * nodeX 26 + nodeF 46 * nodeF 26) := by
  have hp : Real.log ((1435483/3125000 : ℚ) : ℝ) ≤ ((-19448322631/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1689517/3125000 : ℚ) : ℝ) ≤ ((-122998318783/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1435483/3125000 : ℚ)) (a := (-19448322631/25000000000 : ℚ))
      (b := (-122998318783/200000000000 : ℚ)) (t := (3109502269139/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_27 :
    Real.log 2 * nodeT 46 * nodeT 27 ≤
      Real.binEntropy (nodeX 46 * nodeX 27 + nodeF 46 * nodeF 27) := by
  have hp : Real.log ((578127/1250000 : ℚ) : ℝ) ≤ ((-771105262573/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((671873/1250000 : ℚ) : ℝ) ≤ ((-24833179829/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (578127/1250000 : ℚ)) (a := (-771105262573/1000000000000 : ℚ))
      (b := (-24833179829/40000000000 : ℚ)) (t := (6222673441/6250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_28 :
    Real.log 2 * nodeT 46 * nodeT 28 ≤
      Real.binEntropy (nodeX 46 * nodeX 28 + nodeF 46 * nodeF 28) := by
  have hp : Real.log ((181894/390625 : ℚ) : ℝ) ≤ ((-95540490083/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((208731/390625 : ℚ) : ℝ) ≤ ((-626701678863/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (181894/390625 : ℚ)) (a := (-95540490083/125000000000 : ℚ))
      (b := (-626701678863/1000000000000 : ℚ)) (t := (3112795929007/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_29 :
    Real.log 2 * nodeT 46 * nodeT 29 ≤
      Real.binEntropy (nodeX 46 * nodeX 29 + nodeF 46 * nodeF 29) := by
  have hp : Real.log ((1474821/3125000 : ℚ) : ℝ) ≤ ((-75089765669/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1650179/3125000 : ℚ) : ℝ) ≤ ((-159637629077/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1474821/3125000 : ℚ)) (a := (-75089765669/100000000000 : ℚ))
      (b := (-159637629077/250000000000 : ℚ)) (t := (623010973211/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_30 :
    Real.log 2 * nodeT 46 * nodeT 30 ≤
      Real.binEntropy (nodeX 46 * nodeX 30 + nodeF 46 * nodeF 30) := by
  have hp : Real.log ((298265848437/625000000000 : ℚ) : ℝ) ≤ ((-739766452071/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((326734151563/625000000000 : ℚ) : ℝ) ≤ ((-129720960331/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (298265848437/625000000000 : ℚ)) (a := (-739766452071/1000000000000 : ℚ))
      (b := (-129720960331/200000000000 : ℚ)) (t := (3115981129977/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_31 :
    Real.log 2 * nodeT 46 * nodeT 31 ≤
      Real.binEntropy (nodeX 46 * nodeX 31 + nodeF 46 * nodeF 31) := by
  have hp : Real.log ((301428987977/625000000000 : ℚ) : ℝ) ≤ ((-145843438081/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((323571012023/625000000000 : ℚ) : ℝ) ≤ ((-329166524109/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (301428987977/625000000000 : ℚ)) (a := (-145843438081/200000000000 : ℚ))
      (b := (-329166524109/500000000000 : ℚ)) (t := (48693681913/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_32 :
    Real.log 2 * nodeT 46 * nodeT 32 ≤
      Real.binEntropy (nodeX 46 * nodeX 32 + nodeF 46 * nodeF 32) := by
  have hp : Real.log ((76148033451/156250000000 : ℚ) : ℝ) ≤ ((-17969450857/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((80101966549/156250000000 : ℚ) : ℝ) ≤ ((-668156883667/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76148033451/156250000000 : ℚ)) (a := (-17969450857/25000000000 : ℚ))
      (b := (-668156883667/1000000000000 : ℚ)) (t := (31165726673/31250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_33 :
    Real.log 2 * nodeT 46 * nodeT 33 ≤
      Real.binEntropy (nodeX 46 * nodeX 33 + nodeF 46 * nodeF 33) := by
  have hp : Real.log ((306173709861/625000000000 : ℚ) : ℝ) ≤ ((-142719805913/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((318826290139/625000000000 : ℚ) : ℝ) ≤ ((-134621048057/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (306173709861/625000000000 : ℚ)) (a := (-142719805913/200000000000 : ℚ))
      (b := (-134621048057/200000000000 : ℚ)) (t := (3116609443593/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_34 :
    Real.log 2 * nodeT 46 * nodeT 34 ≤
      Real.binEntropy (nodeX 46 * nodeX 34 + nodeF 46 * nodeF 34) := by
  have hp : Real.log ((307755279631/625000000000 : ℚ) : ℝ) ≤ ((-708446729231/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((317244720369/625000000000 : ℚ) : ℝ) ≤ ((-33903909257/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (307755279631/625000000000 : ℚ)) (a := (-708446729231/1000000000000 : ℚ))
      (b := (-33903909257/50000000000 : ℚ)) (t := (3116626896749/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_35 :
    Real.log 2 * nodeT 46 * nodeT 35 ≤
      Real.binEntropy (nodeX 46 * nodeX 35 + nodeF 46 * nodeF 35) := by
  have hp : Real.log ((155459212729/312500000000 : ℚ) : ℝ) ≤ ((-349110534761/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157040787271/312500000000 : ℚ) : ℝ) ≤ ((-68809890603/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (155459212729/312500000000 : ℚ)) (a := (-349110534761/500000000000 : ℚ))
      (b := (-68809890603/100000000000 : ℚ)) (t := (6233269376673/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_36 :
    Real.log 2 * nodeT 46 * nodeT 36 ≤
      Real.binEntropy (nodeX 46 * nodeX 36 + nodeF 46 * nodeF 36) := by
  have hp : Real.log ((157040782499/312500000000 : ℚ) : ℝ) ≤ ((-688098936417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((155459217501/312500000000 : ℚ) : ℝ) ≤ ((-349110519413/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (157040782499/312500000000 : ℚ)) (a := (-688098936417/1000000000000 : ℚ))
      (b := (-349110519413/500000000000 : ℚ)) (t := (6233269376673/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_37 :
    Real.log 2 * nodeT 46 * nodeT 37 ≤
      Real.binEntropy (nodeX 46 * nodeX 37 + nodeF 46 * nodeF 37) := by
  have hp : Real.log ((12689788433/25000000000 : ℚ) : ℝ) ≤ ((-84759776903/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12310211567/25000000000 : ℚ) : ℝ) ≤ ((-35422334911/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12689788433/25000000000 : ℚ)) (a := (-84759776903/125000000000 : ℚ))
      (b := (-35422334911/50000000000 : ℚ)) (t := (3116626896749/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_38 :
    Real.log 2 * nodeT 46 * nodeT 38 ≤
      Real.binEntropy (nodeX 46 * nodeX 38 + nodeF 46 * nodeF 38) := by
  have hp : Real.log ((80101964163/156250000000 : ℚ) : ℝ) ≤ ((-334078456727/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((76148035837/156250000000 : ℚ) : ℝ) ≤ ((-718778002947/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (80101964163/156250000000 : ℚ)) (a := (-334078456727/500000000000 : ℚ))
      (b := (-718778002947/1000000000000 : ℚ)) (t := (31165726673/31250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_39 :
    Real.log 2 * nodeT 46 * nodeT 39 ≤
      Real.binEntropy (nodeX 46 * nodeX 39 + nodeF 46 * nodeF 39) := by
  have hp : Real.log ((160994713211/312500000000 : ℚ) : ℝ) ≤ ((-331616470963/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((151505286789/312500000000 : ℚ) : ℝ) ≤ ((-144796789707/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (160994713211/312500000000 : ℚ)) (a := (-331616470963/500000000000 : ℚ))
      (b := (-144796789707/200000000000 : ℚ)) (t := (1246602263859/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_40 :
    Real.log 2 * nodeT 46 * nodeT 40 ≤
      Real.binEntropy (nodeX 46 * nodeX 40 + nodeF 46 * nodeF 40) := by
  have hp : Real.log ((323571002479/625000000000 : ℚ) : ℝ) ≤ ((-329166538857/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((301428997521/625000000000 : ℚ) : ℝ) ≤ ((-364608579371/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (323571002479/625000000000 : ℚ)) (a := (-329166538857/500000000000 : ℚ))
      (b := (-364608579371/500000000000 : ℚ)) (t := (48693681913/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_41 :
    Real.log 2 * nodeT 46 * nodeT 41 ≤
      Real.binEntropy (nodeX 46 * nodeX 41 + nodeF 46 * nodeF 41) := by
  have hp : Real.log ((326734142019/625000000000 : ℚ) : ℝ) ≤ ((-129720966173/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((298265857981/625000000000 : ℚ) : ℝ) ≤ ((-739766420073/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (326734142019/625000000000 : ℚ)) (a := (-129720966173/200000000000 : ℚ))
      (b := (-739766420073/1000000000000 : ℚ)) (t := (3115981129977/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_42 :
    Real.log 2 * nodeT 46 * nodeT 42 ≤
      Real.binEntropy (nodeX 46 * nodeX 42 + nodeF 46 * nodeF 42) := by
  have hp : Real.log ((164948643923/312500000000 : ℚ) : ℝ) ≤ ((-9983910823/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((147551356077/312500000000 : ℚ) : ℝ) ≤ ((-750428177199/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (164948643923/312500000000 : ℚ)) (a := (-9983910823/15625000000 : ℚ))
      (b := (-750428177199/1000000000000 : ℚ)) (t := (6230350959659/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_43 :
    Real.log 2 * nodeT 46 * nodeT 43 ≤
      Real.binEntropy (nodeX 46 * nodeX 43 + nodeF 46 * nodeF 43) := by
  have hp : Real.log ((333060433673/625000000000 : ℚ) : ℝ) ≤ ((-629427693717/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((291939566327/625000000000 : ℚ) : ℝ) ≤ ((-380602416759/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333060433673/625000000000 : ℚ)) (a := (-629427693717/1000000000000 : ℚ))
      (b := (-380602416759/500000000000 : ℚ)) (t := (3113787018937/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_44 :
    Real.log 2 * nodeT 46 * nodeT 44 ≤
      Real.binEntropy (nodeX 46 * nodeX 44 + nodeF 46 * nodeF 44) := by
  have hp : Real.log ((672447159/1250000000 : ℚ) : ℝ) ≤ ((-309987647941/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((577552841/1250000000 : ℚ) : ℝ) ≤ ((-193024723129/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (672447159/1250000000 : ℚ)) (a := (-309987647941/500000000000 : ℚ))
      (b := (-193024723129/250000000000 : ℚ)) (t := (6223166492657/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_45 :
    Real.log 2 * nodeT 46 * nodeT 45 ≤
      Real.binEntropy (nodeX 46 * nodeX 45 + nodeF 46 * nodeF 45) := by
  have hp : Real.log ((33780514927/62500000000 : ℚ) : ℝ) ≤ ((-615282401929/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((28719485073/62500000000 : ℚ) : ℝ) ≤ ((-777590741933/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33780514927/62500000000 : ℚ)) (a := (-615282401929/1000000000000 : ℚ))
      (b := (-777590741933/1000000000000 : ℚ)) (t := (48595196247/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_46_46 :
    Real.log 2 * nodeT 46 * nodeT 46 ≤
      Real.binEntropy (nodeX 46 * nodeX 46 + nodeF 46 * nodeF 46) := by
  have hp : Real.log ((1060583497/1953125000 : ℚ) : ℝ) ≤ ((-1526528571/2500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((892541503/1953125000 : ℚ) : ℝ) ≤ ((-195778229597/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1060583497/1953125000 : ℚ)) (a := (-1526528571/2500000000 : ℚ))
      (b := (-195778229597/250000000000 : ℚ)) (t := (388536548929/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_46 (j : ℕ) (hj : j ≤ 46) :
    Real.log 2 * nodeT 46 * nodeT j ≤
      Real.binEntropy (nodeX 46 * nodeX j + nodeF 46 * nodeF j) := by
  interval_cases j
  · exact pair_46_00
  · exact pair_46_01
  · exact pair_46_02
  · exact pair_46_03
  · exact pair_46_04
  · exact pair_46_05
  · exact pair_46_06
  · exact pair_46_07
  · exact pair_46_08
  · exact pair_46_09
  · exact pair_46_10
  · exact pair_46_11
  · exact pair_46_12
  · exact pair_46_13
  · exact pair_46_14
  · exact pair_46_15
  · exact pair_46_16
  · exact pair_46_17
  · exact pair_46_18
  · exact pair_46_19
  · exact pair_46_20
  · exact pair_46_21
  · exact pair_46_22
  · exact pair_46_23
  · exact pair_46_24
  · exact pair_46_25
  · exact pair_46_26
  · exact pair_46_27
  · exact pair_46_28
  · exact pair_46_29
  · exact pair_46_30
  · exact pair_46_31
  · exact pair_46_32
  · exact pair_46_33
  · exact pair_46_34
  · exact pair_46_35
  · exact pair_46_36
  · exact pair_46_37
  · exact pair_46_38
  · exact pair_46_39
  · exact pair_46_40
  · exact pair_46_41
  · exact pair_46_42
  · exact pair_46_43
  · exact pair_46_44
  · exact pair_46_45
  · exact pair_46_46

end Frankl.Certificate
