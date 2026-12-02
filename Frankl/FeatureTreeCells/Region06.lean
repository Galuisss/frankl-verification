import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part24576 : CoversIndices TreeLocal 24576 25088 :=
  coversIndices_of_fin 24576 512 (by decide +kernel)

private theorem part25088 : CoversIndices TreeLocal 25088 25600 :=
  coversIndices_of_fin 25088 512 (by decide +kernel)

private theorem part25600 : CoversIndices TreeLocal 25600 26112 :=
  coversIndices_of_fin 25600 512 (by decide +kernel)

private theorem part26112 : CoversIndices TreeLocal 26112 26161 :=
  coversIndices_of_fin 26112 49 (by decide +kernel)

theorem verifiedRegion06 : CoversIndices TreeLocal 24576 26161 :=
  (coversIndices_join part24576 (coversIndices_join part25088 (coversIndices_join part25600 part26112)))

end Frankl.CertificateFeature
