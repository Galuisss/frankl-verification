import Frankl.FeatureTreeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.CertificateFeature

private theorem part16384 : CoversIndices TreeLocal 16384 16896 :=
  coversIndices_of_fin 16384 512 (by decide +kernel)

private theorem part16896 : CoversIndices TreeLocal 16896 17408 :=
  coversIndices_of_fin 16896 512 (by decide +kernel)

private theorem part17408 : CoversIndices TreeLocal 17408 17920 :=
  coversIndices_of_fin 17408 512 (by decide +kernel)

private theorem part17920 : CoversIndices TreeLocal 17920 18432 :=
  coversIndices_of_fin 17920 512 (by decide +kernel)

private theorem part18432 : CoversIndices TreeLocal 18432 18944 :=
  coversIndices_of_fin 18432 512 (by decide +kernel)

private theorem part18944 : CoversIndices TreeLocal 18944 19456 :=
  coversIndices_of_fin 18944 512 (by decide +kernel)

private theorem part19456 : CoversIndices TreeLocal 19456 19968 :=
  coversIndices_of_fin 19456 512 (by decide +kernel)

private theorem part19968 : CoversIndices TreeLocal 19968 20480 :=
  coversIndices_of_fin 19968 512 (by decide +kernel)

theorem verifiedRegion04 : CoversIndices TreeLocal 16384 20480 :=
  (coversIndices_join part16384 (coversIndices_join part16896 (coversIndices_join part17408 (coversIndices_join part17920 (coversIndices_join part18432 (coversIndices_join part18944 (coversIndices_join part19456 part19968)))))))

end Frankl.CertificateFeature
