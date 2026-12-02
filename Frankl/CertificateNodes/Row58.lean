import Frankl.CertificateNodes.Row56

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_58_00 :
    Real.log 2 * nodeT 58 * nodeT 0 ≤
      Real.binEntropy (nodeX 58 * nodeX 0 + nodeF 58 * nodeF 0) := by
  have h : 0 ≤ nodeX 58 * nodeX 0 + nodeF 58 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 0 + nodeF 58 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_01 :
    Real.log 2 * nodeT 58 * nodeT 1 ≤
      Real.binEntropy (nodeX 58 * nodeX 1 + nodeF 58 * nodeF 1) := by
  have h : 0 ≤ nodeX 58 * nodeX 1 + nodeF 58 * nodeF 1 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 1 + nodeF 58 * nodeF 1 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_02 :
    Real.log 2 * nodeT 58 * nodeT 2 ≤
      Real.binEntropy (nodeX 58 * nodeX 2 + nodeF 58 * nodeF 2) := by
  have h : 0 ≤ nodeX 58 * nodeX 2 + nodeF 58 * nodeF 2 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 2 + nodeF 58 * nodeF 2 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_03 :
    Real.log 2 * nodeT 58 * nodeT 3 ≤
      Real.binEntropy (nodeX 58 * nodeX 3 + nodeF 58 * nodeF 3) := by
  have h : 0 ≤ nodeX 58 * nodeX 3 + nodeF 58 * nodeF 3 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 3 + nodeF 58 * nodeF 3 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_04 :
    Real.log 2 * nodeT 58 * nodeT 4 ≤
      Real.binEntropy (nodeX 58 * nodeX 4 + nodeF 58 * nodeF 4) := by
  have h : 0 ≤ nodeX 58 * nodeX 4 + nodeF 58 * nodeF 4 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 4 + nodeF 58 * nodeF 4 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_05 :
    Real.log 2 * nodeT 58 * nodeT 5 ≤
      Real.binEntropy (nodeX 58 * nodeX 5 + nodeF 58 * nodeF 5) := by
  have h : 0 ≤ nodeX 58 * nodeX 5 + nodeF 58 * nodeF 5 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 5 + nodeF 58 * nodeF 5 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_06 :
    Real.log 2 * nodeT 58 * nodeT 6 ≤
      Real.binEntropy (nodeX 58 * nodeX 6 + nodeF 58 * nodeF 6) := by
  have h : 0 ≤ nodeX 58 * nodeX 6 + nodeF 58 * nodeF 6 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 6 + nodeF 58 * nodeF 6 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_07 :
    Real.log 2 * nodeT 58 * nodeT 7 ≤
      Real.binEntropy (nodeX 58 * nodeX 7 + nodeF 58 * nodeF 7) := by
  have h : 0 ≤ nodeX 58 * nodeX 7 + nodeF 58 * nodeF 7 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 7 + nodeF 58 * nodeF 7 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_08 :
    Real.log 2 * nodeT 58 * nodeT 8 ≤
      Real.binEntropy (nodeX 58 * nodeX 8 + nodeF 58 * nodeF 8) := by
  have h : 0 ≤ nodeX 58 * nodeX 8 + nodeF 58 * nodeF 8 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 8 + nodeF 58 * nodeF 8 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_09 :
    Real.log 2 * nodeT 58 * nodeT 9 ≤
      Real.binEntropy (nodeX 58 * nodeX 9 + nodeF 58 * nodeF 9) := by
  have h : 0 ≤ nodeX 58 * nodeX 9 + nodeF 58 * nodeF 9 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 9 + nodeF 58 * nodeF 9 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_10 :
    Real.log 2 * nodeT 58 * nodeT 10 ≤
      Real.binEntropy (nodeX 58 * nodeX 10 + nodeF 58 * nodeF 10) := by
  have h : 0 ≤ nodeX 58 * nodeX 10 + nodeF 58 * nodeF 10 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 10 + nodeF 58 * nodeF 10 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_11 :
    Real.log 2 * nodeT 58 * nodeT 11 ≤
      Real.binEntropy (nodeX 58 * nodeX 11 + nodeF 58 * nodeF 11) := by
  have h : 0 ≤ nodeX 58 * nodeX 11 + nodeF 58 * nodeF 11 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 11 + nodeF 58 * nodeF 11 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_12 :
    Real.log 2 * nodeT 58 * nodeT 12 ≤
      Real.binEntropy (nodeX 58 * nodeX 12 + nodeF 58 * nodeF 12) := by
  have h : 0 ≤ nodeX 58 * nodeX 12 + nodeF 58 * nodeF 12 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 12 + nodeF 58 * nodeF 12 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_13 :
    Real.log 2 * nodeT 58 * nodeT 13 ≤
      Real.binEntropy (nodeX 58 * nodeX 13 + nodeF 58 * nodeF 13) := by
  have h : 0 ≤ nodeX 58 * nodeX 13 + nodeF 58 * nodeF 13 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 13 + nodeF 58 * nodeF 13 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_14 :
    Real.log 2 * nodeT 58 * nodeT 14 ≤
      Real.binEntropy (nodeX 58 * nodeX 14 + nodeF 58 * nodeF 14) := by
  have h : 0 ≤ nodeX 58 * nodeX 14 + nodeF 58 * nodeF 14 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 14 + nodeF 58 * nodeF 14 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_15 :
    Real.log 2 * nodeT 58 * nodeT 15 ≤
      Real.binEntropy (nodeX 58 * nodeX 15 + nodeF 58 * nodeF 15) := by
  have h : 0 ≤ nodeX 58 * nodeX 15 + nodeF 58 * nodeF 15 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 15 + nodeF 58 * nodeF 15 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_16 :
    Real.log 2 * nodeT 58 * nodeT 16 ≤
      Real.binEntropy (nodeX 58 * nodeX 16 + nodeF 58 * nodeF 16) := by
  have h : 0 ≤ nodeX 58 * nodeX 16 + nodeF 58 * nodeF 16 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 16 + nodeF 58 * nodeF 16 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_17 :
    Real.log 2 * nodeT 58 * nodeT 17 ≤
      Real.binEntropy (nodeX 58 * nodeX 17 + nodeF 58 * nodeF 17) := by
  have h : 0 ≤ nodeX 58 * nodeX 17 + nodeF 58 * nodeF 17 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 17 + nodeF 58 * nodeF 17 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_18 :
    Real.log 2 * nodeT 58 * nodeT 18 ≤
      Real.binEntropy (nodeX 58 * nodeX 18 + nodeF 58 * nodeF 18) := by
  have h : 0 ≤ nodeX 58 * nodeX 18 + nodeF 58 * nodeF 18 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 18 + nodeF 58 * nodeF 18 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_19 :
    Real.log 2 * nodeT 58 * nodeT 19 ≤
      Real.binEntropy (nodeX 58 * nodeX 19 + nodeF 58 * nodeF 19) := by
  have h : 0 ≤ nodeX 58 * nodeX 19 + nodeF 58 * nodeF 19 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 19 + nodeF 58 * nodeF 19 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_20 :
    Real.log 2 * nodeT 58 * nodeT 20 ≤
      Real.binEntropy (nodeX 58 * nodeX 20 + nodeF 58 * nodeF 20) := by
  have h : 0 ≤ nodeX 58 * nodeX 20 + nodeF 58 * nodeF 20 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 20 + nodeF 58 * nodeF 20 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_21 :
    Real.log 2 * nodeT 58 * nodeT 21 ≤
      Real.binEntropy (nodeX 58 * nodeX 21 + nodeF 58 * nodeF 21) := by
  have h : 0 ≤ nodeX 58 * nodeX 21 + nodeF 58 * nodeF 21 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 21 + nodeF 58 * nodeF 21 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_22 :
    Real.log 2 * nodeT 58 * nodeT 22 ≤
      Real.binEntropy (nodeX 58 * nodeX 22 + nodeF 58 * nodeF 22) := by
  have h : 0 ≤ nodeX 58 * nodeX 22 + nodeF 58 * nodeF 22 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 22 + nodeF 58 * nodeF 22 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_23 :
    Real.log 2 * nodeT 58 * nodeT 23 ≤
      Real.binEntropy (nodeX 58 * nodeX 23 + nodeF 58 * nodeF 23) := by
  have h : 0 ≤ nodeX 58 * nodeX 23 + nodeF 58 * nodeF 23 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 23 + nodeF 58 * nodeF 23 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_24 :
    Real.log 2 * nodeT 58 * nodeT 24 ≤
      Real.binEntropy (nodeX 58 * nodeX 24 + nodeF 58 * nodeF 24) := by
  have h : 0 ≤ nodeX 58 * nodeX 24 + nodeF 58 * nodeF 24 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 24 + nodeF 58 * nodeF 24 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_25 :
    Real.log 2 * nodeT 58 * nodeT 25 ≤
      Real.binEntropy (nodeX 58 * nodeX 25 + nodeF 58 * nodeF 25) := by
  have h : 0 ≤ nodeX 58 * nodeX 25 + nodeF 58 * nodeF 25 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 25 + nodeF 58 * nodeF 25 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_26 :
    Real.log 2 * nodeT 58 * nodeT 26 ≤
      Real.binEntropy (nodeX 58 * nodeX 26 + nodeF 58 * nodeF 26) := by
  have h : 0 ≤ nodeX 58 * nodeX 26 + nodeF 58 * nodeF 26 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 26 + nodeF 58 * nodeF 26 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_27 :
    Real.log 2 * nodeT 58 * nodeT 27 ≤
      Real.binEntropy (nodeX 58 * nodeX 27 + nodeF 58 * nodeF 27) := by
  have h : 0 ≤ nodeX 58 * nodeX 27 + nodeF 58 * nodeF 27 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 27 + nodeF 58 * nodeF 27 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_28 :
    Real.log 2 * nodeT 58 * nodeT 28 ≤
      Real.binEntropy (nodeX 58 * nodeX 28 + nodeF 58 * nodeF 28) := by
  have h : 0 ≤ nodeX 58 * nodeX 28 + nodeF 58 * nodeF 28 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 28 + nodeF 58 * nodeF 28 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_29 :
    Real.log 2 * nodeT 58 * nodeT 29 ≤
      Real.binEntropy (nodeX 58 * nodeX 29 + nodeF 58 * nodeF 29) := by
  have h : 0 ≤ nodeX 58 * nodeX 29 + nodeF 58 * nodeF 29 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 29 + nodeF 58 * nodeF 29 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_30 :
    Real.log 2 * nodeT 58 * nodeT 30 ≤
      Real.binEntropy (nodeX 58 * nodeX 30 + nodeF 58 * nodeF 30) := by
  have h : 0 ≤ nodeX 58 * nodeX 30 + nodeF 58 * nodeF 30 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 30 + nodeF 58 * nodeF 30 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_31 :
    Real.log 2 * nodeT 58 * nodeT 31 ≤
      Real.binEntropy (nodeX 58 * nodeX 31 + nodeF 58 * nodeF 31) := by
  have h : 0 ≤ nodeX 58 * nodeX 31 + nodeF 58 * nodeF 31 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 31 + nodeF 58 * nodeF 31 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_32 :
    Real.log 2 * nodeT 58 * nodeT 32 ≤
      Real.binEntropy (nodeX 58 * nodeX 32 + nodeF 58 * nodeF 32) := by
  have h : 0 ≤ nodeX 58 * nodeX 32 + nodeF 58 * nodeF 32 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 32 + nodeF 58 * nodeF 32 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_33 :
    Real.log 2 * nodeT 58 * nodeT 33 ≤
      Real.binEntropy (nodeX 58 * nodeX 33 + nodeF 58 * nodeF 33) := by
  have h : 0 ≤ nodeX 58 * nodeX 33 + nodeF 58 * nodeF 33 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 33 + nodeF 58 * nodeF 33 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_34 :
    Real.log 2 * nodeT 58 * nodeT 34 ≤
      Real.binEntropy (nodeX 58 * nodeX 34 + nodeF 58 * nodeF 34) := by
  have h : 0 ≤ nodeX 58 * nodeX 34 + nodeF 58 * nodeF 34 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 34 + nodeF 58 * nodeF 34 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_35 :
    Real.log 2 * nodeT 58 * nodeT 35 ≤
      Real.binEntropy (nodeX 58 * nodeX 35 + nodeF 58 * nodeF 35) := by
  have h : 0 ≤ nodeX 58 * nodeX 35 + nodeF 58 * nodeF 35 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 35 + nodeF 58 * nodeF 35 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_36 :
    Real.log 2 * nodeT 58 * nodeT 36 ≤
      Real.binEntropy (nodeX 58 * nodeX 36 + nodeF 58 * nodeF 36) := by
  have h : 0 ≤ nodeX 58 * nodeX 36 + nodeF 58 * nodeF 36 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 36 + nodeF 58 * nodeF 36 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_37 :
    Real.log 2 * nodeT 58 * nodeT 37 ≤
      Real.binEntropy (nodeX 58 * nodeX 37 + nodeF 58 * nodeF 37) := by
  have h : 0 ≤ nodeX 58 * nodeX 37 + nodeF 58 * nodeF 37 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 37 + nodeF 58 * nodeF 37 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_38 :
    Real.log 2 * nodeT 58 * nodeT 38 ≤
      Real.binEntropy (nodeX 58 * nodeX 38 + nodeF 58 * nodeF 38) := by
  have h : 0 ≤ nodeX 58 * nodeX 38 + nodeF 58 * nodeF 38 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 38 + nodeF 58 * nodeF 38 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_39 :
    Real.log 2 * nodeT 58 * nodeT 39 ≤
      Real.binEntropy (nodeX 58 * nodeX 39 + nodeF 58 * nodeF 39) := by
  have h : 0 ≤ nodeX 58 * nodeX 39 + nodeF 58 * nodeF 39 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 39 + nodeF 58 * nodeF 39 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_40 :
    Real.log 2 * nodeT 58 * nodeT 40 ≤
      Real.binEntropy (nodeX 58 * nodeX 40 + nodeF 58 * nodeF 40) := by
  have h : 0 ≤ nodeX 58 * nodeX 40 + nodeF 58 * nodeF 40 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 40 + nodeF 58 * nodeF 40 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_41 :
    Real.log 2 * nodeT 58 * nodeT 41 ≤
      Real.binEntropy (nodeX 58 * nodeX 41 + nodeF 58 * nodeF 41) := by
  have h : 0 ≤ nodeX 58 * nodeX 41 + nodeF 58 * nodeF 41 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 41 + nodeF 58 * nodeF 41 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_42 :
    Real.log 2 * nodeT 58 * nodeT 42 ≤
      Real.binEntropy (nodeX 58 * nodeX 42 + nodeF 58 * nodeF 42) := by
  have h : 0 ≤ nodeX 58 * nodeX 42 + nodeF 58 * nodeF 42 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 42 + nodeF 58 * nodeF 42 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_43 :
    Real.log 2 * nodeT 58 * nodeT 43 ≤
      Real.binEntropy (nodeX 58 * nodeX 43 + nodeF 58 * nodeF 43) := by
  have h : 0 ≤ nodeX 58 * nodeX 43 + nodeF 58 * nodeF 43 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 43 + nodeF 58 * nodeF 43 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_44 :
    Real.log 2 * nodeT 58 * nodeT 44 ≤
      Real.binEntropy (nodeX 58 * nodeX 44 + nodeF 58 * nodeF 44) := by
  have h : 0 ≤ nodeX 58 * nodeX 44 + nodeF 58 * nodeF 44 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 44 + nodeF 58 * nodeF 44 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_45 :
    Real.log 2 * nodeT 58 * nodeT 45 ≤
      Real.binEntropy (nodeX 58 * nodeX 45 + nodeF 58 * nodeF 45) := by
  have h : 0 ≤ nodeX 58 * nodeX 45 + nodeF 58 * nodeF 45 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 45 + nodeF 58 * nodeF 45 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_46 :
    Real.log 2 * nodeT 58 * nodeT 46 ≤
      Real.binEntropy (nodeX 58 * nodeX 46 + nodeF 58 * nodeF 46) := by
  have h : 0 ≤ nodeX 58 * nodeX 46 + nodeF 58 * nodeF 46 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 46 + nodeF 58 * nodeF 46 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_47 :
    Real.log 2 * nodeT 58 * nodeT 47 ≤
      Real.binEntropy (nodeX 58 * nodeX 47 + nodeF 58 * nodeF 47) := by
  have h : 0 ≤ nodeX 58 * nodeX 47 + nodeF 58 * nodeF 47 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 47 + nodeF 58 * nodeF 47 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_48 :
    Real.log 2 * nodeT 58 * nodeT 48 ≤
      Real.binEntropy (nodeX 58 * nodeX 48 + nodeF 58 * nodeF 48) := by
  have h : 0 ≤ nodeX 58 * nodeX 48 + nodeF 58 * nodeF 48 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 48 + nodeF 58 * nodeF 48 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_49 :
    Real.log 2 * nodeT 58 * nodeT 49 ≤
      Real.binEntropy (nodeX 58 * nodeX 49 + nodeF 58 * nodeF 49) := by
  have h : 0 ≤ nodeX 58 * nodeX 49 + nodeF 58 * nodeF 49 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 49 + nodeF 58 * nodeF 49 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_50 :
    Real.log 2 * nodeT 58 * nodeT 50 ≤
      Real.binEntropy (nodeX 58 * nodeX 50 + nodeF 58 * nodeF 50) := by
  have h : 0 ≤ nodeX 58 * nodeX 50 + nodeF 58 * nodeF 50 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 50 + nodeF 58 * nodeF 50 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_51 :
    Real.log 2 * nodeT 58 * nodeT 51 ≤
      Real.binEntropy (nodeX 58 * nodeX 51 + nodeF 58 * nodeF 51) := by
  have h : 0 ≤ nodeX 58 * nodeX 51 + nodeF 58 * nodeF 51 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 51 + nodeF 58 * nodeF 51 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_52 :
    Real.log 2 * nodeT 58 * nodeT 52 ≤
      Real.binEntropy (nodeX 58 * nodeX 52 + nodeF 58 * nodeF 52) := by
  have h : 0 ≤ nodeX 58 * nodeX 52 + nodeF 58 * nodeF 52 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 52 + nodeF 58 * nodeF 52 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_53 :
    Real.log 2 * nodeT 58 * nodeT 53 ≤
      Real.binEntropy (nodeX 58 * nodeX 53 + nodeF 58 * nodeF 53) := by
  have h : 0 ≤ nodeX 58 * nodeX 53 + nodeF 58 * nodeF 53 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 53 + nodeF 58 * nodeF 53 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_54 :
    Real.log 2 * nodeT 58 * nodeT 54 ≤
      Real.binEntropy (nodeX 58 * nodeX 54 + nodeF 58 * nodeF 54) := by
  have h : 0 ≤ nodeX 58 * nodeX 54 + nodeF 58 * nodeF 54 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 54 + nodeF 58 * nodeF 54 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_55 :
    Real.log 2 * nodeT 58 * nodeT 55 ≤
      Real.binEntropy (nodeX 58 * nodeX 55 + nodeF 58 * nodeF 55) := by
  have h : 0 ≤ nodeX 58 * nodeX 55 + nodeF 58 * nodeF 55 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 55 + nodeF 58 * nodeF 55 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_56 :
    Real.log 2 * nodeT 58 * nodeT 56 ≤
      Real.binEntropy (nodeX 58 * nodeX 56 + nodeF 58 * nodeF 56) := by
  have h : 0 ≤ nodeX 58 * nodeX 56 + nodeF 58 * nodeF 56 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 56 + nodeF 58 * nodeF 56 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_57 :
    Real.log 2 * nodeT 58 * nodeT 57 ≤
      Real.binEntropy (nodeX 58 * nodeX 57 + nodeF 58 * nodeF 57) := by
  have h : 0 ≤ nodeX 58 * nodeX 57 + nodeF 58 * nodeF 57 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 57 + nodeF 58 * nodeF 57 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_58_58 :
    Real.log 2 * nodeT 58 * nodeT 58 ≤
      Real.binEntropy (nodeX 58 * nodeX 58 + nodeF 58 * nodeF 58) := by
  have h : 0 ≤ nodeX 58 * nodeX 58 + nodeF 58 * nodeF 58 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 58 * nodeX 58 + nodeF 58 * nodeF 58 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem row_58 (j : ℕ) (hj : j ≤ 58) :
    Real.log 2 * nodeT 58 * nodeT j ≤
      Real.binEntropy (nodeX 58 * nodeX j + nodeF 58 * nodeF j) := by
  interval_cases j
  · exact pair_58_00
  · exact pair_58_01
  · exact pair_58_02
  · exact pair_58_03
  · exact pair_58_04
  · exact pair_58_05
  · exact pair_58_06
  · exact pair_58_07
  · exact pair_58_08
  · exact pair_58_09
  · exact pair_58_10
  · exact pair_58_11
  · exact pair_58_12
  · exact pair_58_13
  · exact pair_58_14
  · exact pair_58_15
  · exact pair_58_16
  · exact pair_58_17
  · exact pair_58_18
  · exact pair_58_19
  · exact pair_58_20
  · exact pair_58_21
  · exact pair_58_22
  · exact pair_58_23
  · exact pair_58_24
  · exact pair_58_25
  · exact pair_58_26
  · exact pair_58_27
  · exact pair_58_28
  · exact pair_58_29
  · exact pair_58_30
  · exact pair_58_31
  · exact pair_58_32
  · exact pair_58_33
  · exact pair_58_34
  · exact pair_58_35
  · exact pair_58_36
  · exact pair_58_37
  · exact pair_58_38
  · exact pair_58_39
  · exact pair_58_40
  · exact pair_58_41
  · exact pair_58_42
  · exact pair_58_43
  · exact pair_58_44
  · exact pair_58_45
  · exact pair_58_46
  · exact pair_58_47
  · exact pair_58_48
  · exact pair_58_49
  · exact pair_58_50
  · exact pair_58_51
  · exact pair_58_52
  · exact pair_58_53
  · exact pair_58_54
  · exact pair_58_55
  · exact pair_58_56
  · exact pair_58_57
  · exact pair_58_58

end Frankl.Certificate
