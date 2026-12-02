import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part8192 : CoversIndices TreeLocal 8192 8704 :=
  coversIndices_of_fin 8192 512 (by decide +kernel)

private theorem part8704 : CoversIndices TreeLocal 8704 9216 :=
  coversIndices_of_fin 8704 512 (by decide +kernel)

private theorem part9216 : CoversIndices TreeLocal 9216 9728 :=
  coversIndices_of_fin 9216 512 (by decide +kernel)

private theorem part9728 : CoversIndices TreeLocal 9728 10240 :=
  coversIndices_of_fin 9728 512 (by decide +kernel)

private theorem part10240 : CoversIndices TreeLocal 10240 10752 :=
  coversIndices_of_fin 10240 512 (by decide +kernel)

private theorem part10752 : CoversIndices TreeLocal 10752 11264 :=
  coversIndices_of_fin 10752 512 (by decide +kernel)

private theorem part11264 : CoversIndices TreeLocal 11264 11776 :=
  coversIndices_of_fin 11264 512 (by decide +kernel)

private theorem part11776 : CoversIndices TreeLocal 11776 12288 :=
  coversIndices_of_fin 11776 512 (by decide +kernel)

theorem verifiedRegion02 : CoversIndices TreeLocal 8192 12288 :=
  (coversIndices_join part8192 (coversIndices_join part8704 (coversIndices_join part9216 (coversIndices_join part9728 (coversIndices_join part10240 (coversIndices_join part10752 (coversIndices_join part11264 part11776)))))))

end Frankl.CertificateFeature
