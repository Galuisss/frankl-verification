import Frankl.FeatureTreeCells.Region00
import Frankl.FeatureTreeCells.Region01
import Frankl.FeatureTreeCells.Region02
import Frankl.FeatureTreeCells.Region03
import Frankl.FeatureTreeCells.Region04
import Frankl.FeatureTreeCells.Region05
import Frankl.FeatureTreeCells.Region06

namespace Frankl.CertificateFeature

theorem all_tree_nodes (i : Fin 26161) : TreeLocal i.val := by
  have H : CoversIndices TreeLocal 0 26161 := (coversIndices_join verifiedRegion00 (coversIndices_join verifiedRegion01 (coversIndices_join verifiedRegion02 (coversIndices_join verifiedRegion03 (coversIndices_join verifiedRegion04 (coversIndices_join verifiedRegion05 verifiedRegion06))))))
  exact H i.val (Nat.zero_le _) i.isLt

end Frankl.CertificateFeature
