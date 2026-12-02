import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part12288 : CoversIndices TreeLocal 12288 12800 :=
  coversIndices_of_fin 12288 512 (by decide +kernel)

private theorem part12800 : CoversIndices TreeLocal 12800 13312 :=
  coversIndices_of_fin 12800 512 (by decide +kernel)

private theorem part13312 : CoversIndices TreeLocal 13312 13824 :=
  coversIndices_of_fin 13312 512 (by decide +kernel)

private theorem part13824 : CoversIndices TreeLocal 13824 14336 :=
  coversIndices_of_fin 13824 512 (by decide +kernel)

private theorem part14336 : CoversIndices TreeLocal 14336 14848 :=
  coversIndices_of_fin 14336 512 (by decide +kernel)

private theorem part14848 : CoversIndices TreeLocal 14848 15360 :=
  coversIndices_of_fin 14848 512 (by decide +kernel)

private theorem part15360 : CoversIndices TreeLocal 15360 15872 :=
  coversIndices_of_fin 15360 512 (by decide +kernel)

private theorem part15872 : CoversIndices TreeLocal 15872 16384 :=
  coversIndices_of_fin 15872 512 (by decide +kernel)

theorem verifiedRegion03 : CoversIndices TreeLocal 12288 16384 :=
  (coversIndices_join part12288 (coversIndices_join part12800 (coversIndices_join part13312 (coversIndices_join part13824 (coversIndices_join part14336 (coversIndices_join part14848 (coversIndices_join part15360 part15872)))))))

end Frankl.CertificateFeature
