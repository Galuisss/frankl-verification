import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part20480 : CoversIndices TreeLocal 20480 20992 :=
  coversIndices_of_fin 20480 512 (by decide +kernel)

private theorem part20992 : CoversIndices TreeLocal 20992 21504 :=
  coversIndices_of_fin 20992 512 (by decide +kernel)

private theorem part21504 : CoversIndices TreeLocal 21504 22016 :=
  coversIndices_of_fin 21504 512 (by decide +kernel)

private theorem part22016 : CoversIndices TreeLocal 22016 22528 :=
  coversIndices_of_fin 22016 512 (by decide +kernel)

private theorem part22528 : CoversIndices TreeLocal 22528 23040 :=
  coversIndices_of_fin 22528 512 (by decide +kernel)

private theorem part23040 : CoversIndices TreeLocal 23040 23552 :=
  coversIndices_of_fin 23040 512 (by decide +kernel)

private theorem part23552 : CoversIndices TreeLocal 23552 24064 :=
  coversIndices_of_fin 23552 512 (by decide +kernel)

private theorem part24064 : CoversIndices TreeLocal 24064 24576 :=
  coversIndices_of_fin 24064 512 (by decide +kernel)

theorem verifiedRegion05 : CoversIndices TreeLocal 20480 24576 :=
  (coversIndices_join part20480 (coversIndices_join part20992 (coversIndices_join part21504 (coversIndices_join part22016 (coversIndices_join part22528 (coversIndices_join part23040 (coversIndices_join part23552 part24064)))))))

end Frankl.CertificateFeature
