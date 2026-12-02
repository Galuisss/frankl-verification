import Frankl.CertificateEndpointCache

namespace Frankl.CertificateFeature
open Numerics

/-- Transfer an endpoint check through the cached point equalities. -/
theorem endpoint_residual_check {A B : EndpointCache} {a b lower upper : ℚ}
    {increasing : Bool} (hA : A.Valid a) (hB : B.Valid b)
    (h : checkResidualBox (endpointHull increasing (cachedD A) (cachedD B)) lower upper=true) :
    checkResidualBox (residualFeatureMonotoneBox increasing a b) lower upper=true := by
  simpa only [residualFeatureMonotoneBox,←cachedD_eq hA,←cachedD_eq hB] using h

theorem endpoint_baseline_check {A B : EndpointCache} {a b lower upper : ℚ}
    {increasing : Bool} (hA : A.Valid a) (hB : B.Valid b)
    (h : checkResidualBox (endpointHull increasing (cachedW A).root (cachedW B).root) lower upper=true) :
    checkResidualBox (baselineAmplitudeMonotoneBox increasing a b) lower upper=true := by
  simpa only [baselineAmplitudeMonotoneBox,baselineAmplitudeValueBox,←cachedW_eq hA,←cachedW_eq hB] using h

theorem endpoint_arc_check {A B : EndpointCache} {a b lower upper : ℚ}
    {increasing : Bool} (hA : A.Valid a) (hB : B.Valid b)
    (h : checkResidualBox (endpointHull increasing (cachedG A).root (cachedG B).root) lower upper=true) :
    checkResidualBox (arcAmplitudeMonotoneBox increasing a b) lower upper=true := by
  simpa only [arcAmplitudeMonotoneBox,arcAmplitudeValueBox,←cachedG_eq hA,←cachedG_eq hB] using h

end Frankl.CertificateFeature
