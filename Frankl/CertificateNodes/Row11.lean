import Frankl.CertificateNodes.Row09

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_11_00 :
    Real.log 2 * nodeT 11 * nodeT 0 ≤
      Real.binEntropy (nodeX 11 * nodeX 0 + nodeF 11 * nodeF 0) := by
  have h : 0 ≤ nodeX 11 * nodeX 0 + nodeF 11 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 11 * nodeX 0 + nodeF 11 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_11_01 :
    Real.log 2 * nodeT 11 * nodeT 1 ≤
      Real.binEntropy (nodeX 11 * nodeX 1 + nodeF 11 * nodeF 1) := by
  have hp : Real.log ((11/800 : ℚ) : ℝ) ≤ ((-2143358227433/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((789/800 : ℚ) : ℝ) ≤ ((-13845406819/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/800 : ℚ)) (a := (-2143358227433/500000000000 : ℚ))
      (b := (-13845406819/1000000000000 : ℚ)) (t := (223331472067/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_02 :
    Real.log 2 * nodeT 11 * nodeT 2 ≤
      Real.binEntropy (nodeX 11 * nodeX 2 + nodeF 11 * nodeF 2) := by
  have hp : Real.log ((11/400 : ℚ) : ℝ) ≤ ((-1796784637153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((389/400 : ℚ) : ℝ) ≤ ((-13942601743/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/400 : ℚ)) (a := (-1796784637153/500000000000 : ℚ))
      (b := (-13942601743/500000000000 : ℚ)) (t := (126346314127/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_03 :
    Real.log 2 * nodeT 11 * nodeT 3 ≤
      Real.binEntropy (nodeX 11 * nodeX 3 + nodeF 11 * nodeF 3) := by
  have hp : Real.log ((33/800 : ℚ) : ℝ) ≤ ((-1594052083099/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((767/800 : ℚ) : ℝ) ≤ ((-42124926297/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/800 : ℚ)) (a := (-1594052083099/500000000000 : ℚ))
      (b := (-42124926297/1000000000000 : ℚ)) (t := (2263586535617/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_04 :
    Real.log 2 * nodeT 11 * nodeT 4 ≤
      Real.binEntropy (nodeX 11 * nodeX 4 + nodeF 11 * nodeF 4) := by
  have hp : Real.log ((11/200 : ℚ) : ℝ) ≤ ((-1450211046873/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((189/200 : ℚ) : ℝ) ≤ ((-11314070297/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/200 : ℚ)) (a := (-1450211046873/500000000000 : ℚ))
      (b := (-11314070297/200000000000 : ℚ)) (t := (14270242845067/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_05 :
    Real.log 2 * nodeT 11 * nodeT 5 ≤
      Real.binEntropy (nodeX 11 * nodeX 5 + nodeF 11 * nodeF 5) := by
  have hp : Real.log ((11/160 : ℚ) : ℝ) ≤ ((-83664954451/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149/160 : ℚ) : ℝ) ≤ ((-14245501857/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/160 : ℚ)) (a := (-83664954451/31250000000 : ℚ))
      (b := (-14245501857/200000000000 : ℚ)) (t := (2124437877089/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_06 :
    Real.log 2 * nodeT 11 * nodeT 6 ≤
      Real.binEntropy (nodeX 11 * nodeX 6 + nodeF 11 * nodeF 6) := by
  have hp : Real.log ((33/400 : ℚ) : ℝ) ≤ ((-1247478492819/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((367/400 : ℚ) : ℝ) ≤ ((-1722053981/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/400 : ℚ)) (a := (-1247478492819/500000000000 : ℚ))
      (b := (-1722053981/20000000000 : ℚ)) (t := (9762132897209/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_07 :
    Real.log 2 * nodeT 11 * nodeT 7 ≤
      Real.binEntropy (nodeX 11 * nodeX 7 + nodeF 11 * nodeF 7) := by
  have hp : Real.log ((77/800 : ℚ) : ℝ) ≤ ((-2340806305811/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((723/800 : ℚ) : ℝ) ≤ ((-50601252753/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (77/800 : ℚ)) (a := (-2340806305811/1000000000000 : ℚ))
      (b := (-50601252753/500000000000 : ℚ)) (t := (21875928209773/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_08 :
    Real.log 2 * nodeT 11 * nodeT 8 ≤
      Real.binEntropy (nodeX 11 * nodeX 8 + nodeF 11 * nodeF 8) := by
  have hp : Real.log ((11/100 : ℚ) : ℝ) ≤ ((-1103637456593/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((89/100 : ℚ) : ℝ) ≤ ((-29133454063/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/100 : ℚ)) (a := (-1103637456593/500000000000 : ℚ))
      (b := (-29133454063/250000000000 : ℚ)) (t := (23972537872921/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_09 :
    Real.log 2 * nodeT 11 * nodeT 9 ≤
      Real.binEntropy (nodeX 11 * nodeX 9 + nodeF 11 * nodeF 9) := by
  have hp : Real.log ((99/800 : ℚ) : ℝ) ≤ ((-208949187753/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((701/800 : ℚ) : ℝ) ≤ ((-13210384063/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/800 : ℚ)) (a := (-208949187753/100000000000 : ℚ))
      (b := (-13210384063/100000000000 : ℚ)) (t := (51442969164763/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_10 :
    Real.log 2 * nodeT 11 * nodeT 10 ≤
      Real.binEntropy (nodeX 11 * nodeX 10 + nodeF 11 * nodeF 10) := by
  have hp : Real.log ((11/80 : ℚ) : ℝ) ≤ ((-124008210117/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((69/80 : ℚ) : ℝ) ≤ ((-147920130073/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/80 : ℚ)) (a := (-124008210117/62500000000 : ℚ))
      (b := (-147920130073/1000000000000 : ℚ)) (t := (27325203986091/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_11_11 :
    Real.log 2 * nodeT 11 * nodeT 11 ≤
      Real.binEntropy (nodeX 11 * nodeX 11 + nodeF 11 * nodeF 11) := by
  have hp : Real.log ((121/800 : ℚ) : ℝ) ≤ ((-472205295517/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((679/800 : ℚ) : ℝ) ≤ ((-81995300053/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (121/800 : ℚ)) (a := (-472205295517/250000000000 : ℚ))
      (b := (-81995300053/500000000000 : ℚ)) (t := (57590234525329/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_11 (j : ℕ) (hj : j ≤ 11) :
    Real.log 2 * nodeT 11 * nodeT j ≤
      Real.binEntropy (nodeX 11 * nodeX j + nodeF 11 * nodeF j) := by
  interval_cases j
  · exact pair_11_00
  · exact pair_11_01
  · exact pair_11_02
  · exact pair_11_03
  · exact pair_11_04
  · exact pair_11_05
  · exact pair_11_06
  · exact pair_11_07
  · exact pair_11_08
  · exact pair_11_09
  · exact pair_11_10
  · exact pair_11_11

end Frankl.Certificate
