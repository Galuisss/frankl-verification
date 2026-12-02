import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part0 : CoversIndices TreeLocal 0 512 :=
  coversIndices_of_fin 0 512 (by decide +kernel)

private theorem part512 : CoversIndices TreeLocal 512 1024 :=
  coversIndices_of_fin 512 512 (by decide +kernel)

private theorem part1024 : CoversIndices TreeLocal 1024 1536 :=
  coversIndices_of_fin 1024 512 (by decide +kernel)

private theorem part1536 : CoversIndices TreeLocal 1536 2048 :=
  coversIndices_of_fin 1536 512 (by decide +kernel)

private theorem part2048 : CoversIndices TreeLocal 2048 2560 :=
  coversIndices_of_fin 2048 512 (by decide +kernel)

private theorem part2560 : CoversIndices TreeLocal 2560 3072 :=
  coversIndices_of_fin 2560 512 (by decide +kernel)

private theorem part3072 : CoversIndices TreeLocal 3072 3584 :=
  coversIndices_of_fin 3072 512 (by decide +kernel)

private theorem part3584 : CoversIndices TreeLocal 3584 4096 :=
  coversIndices_of_fin 3584 512 (by decide +kernel)

theorem verifiedRegion00 : CoversIndices TreeLocal 0 4096 :=
  (coversIndices_join part0 (coversIndices_join part512 (coversIndices_join part1024 (coversIndices_join part1536 (coversIndices_join part2048 (coversIndices_join part2560 (coversIndices_join part3072 part3584)))))))

end Frankl.CertificateFeature
