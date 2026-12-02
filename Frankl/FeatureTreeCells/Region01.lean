import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part4096 : CoversIndices TreeLocal 4096 4608 :=
  coversIndices_of_fin 4096 512 (by decide +kernel)

private theorem part4608 : CoversIndices TreeLocal 4608 5120 :=
  coversIndices_of_fin 4608 512 (by decide +kernel)

private theorem part5120 : CoversIndices TreeLocal 5120 5632 :=
  coversIndices_of_fin 5120 512 (by decide +kernel)

private theorem part5632 : CoversIndices TreeLocal 5632 6144 :=
  coversIndices_of_fin 5632 512 (by decide +kernel)

private theorem part6144 : CoversIndices TreeLocal 6144 6656 :=
  coversIndices_of_fin 6144 512 (by decide +kernel)

private theorem part6656 : CoversIndices TreeLocal 6656 7168 :=
  coversIndices_of_fin 6656 512 (by decide +kernel)

private theorem part7168 : CoversIndices TreeLocal 7168 7680 :=
  coversIndices_of_fin 7168 512 (by decide +kernel)

private theorem part7680 : CoversIndices TreeLocal 7680 8192 :=
  coversIndices_of_fin 7680 512 (by decide +kernel)

theorem verifiedRegion01 : CoversIndices TreeLocal 4096 8192 :=
  (coversIndices_join part4096 (coversIndices_join part4608 (coversIndices_join part5120 (coversIndices_join part5632 (coversIndices_join part6144 (coversIndices_join part6656 (coversIndices_join part7168 part7680)))))))

end Frankl.CertificateFeature
