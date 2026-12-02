import Frankl.CertificateNodeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_00_00 :
    Real.log 2 * nodeT 0 * nodeT 0 ≤
      Real.binEntropy (nodeX 0 * nodeX 0 + nodeF 0 * nodeF 0) := by
  have h : 0 ≤ nodeX 0 * nodeX 0 + nodeF 0 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 0 * nodeX 0 + nodeF 0 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem row_00 (j : ℕ) (hj : j ≤ 0) :
    Real.log 2 * nodeT 0 * nodeT j ≤
      Real.binEntropy (nodeX 0 * nodeX j + nodeF 0 * nodeF j) := by
  interval_cases j
  · exact pair_00_00

end Frankl.Certificate
