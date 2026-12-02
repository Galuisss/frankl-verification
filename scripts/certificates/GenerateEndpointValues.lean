import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.CertificateEndpointCache
import Frankl.CertificateCoarseBoxes
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
private def rq (q : ℚ) : String := s!"(⟨{q.num},{q.den},by decide,by decide⟩ : ℚ)"
private def boxLit (B : Box) : String := match B with
  | none => "none"
  | some R => s!"(some ⟨{rq R.lo},{rq R.hi},by decide +kernel⟩)"
private def u32 (bytes : ByteArray) (offset : ℕ) : ℕ := Id.run do
  let mut value := 0
  for j in [:4] do value := value ||| (bytes[offset+j]!.toNat <<< (8*j))
  return value
def generate : IO Unit := do
  let atoms ← IO.FS.readBinFile "Frankl/CertificateRanks/FeatureAtoms.bin"
  IO.FS.createDirAll "Frankl/CertificateEndpointValues"
  for part in [:103] do
    let label := String.ofList (List.replicate (3-(toString part).length) '0') ++ toString part
    let path := s!"Frankl/CertificateEndpointValues/Part{label}.lean"
    let mut src := "import Frankl.CertificateEndpointCache\n"
    if part≥2 then
      let prev := String.ofList (List.replicate (3-(toString (part-2)).length) '0') ++ toString (part-2)
      src := src ++ s!"import Frankl.CertificateEndpointValues.Part{prev}\n"
    src := src ++ "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Frankl.CertificateFeature\nopen Frankl.Numerics\n"
    for i in [128*part:min 13168 (128*(part+1))] do
      let address := if i<13167 then u32 atoms (12*i) else 153600
      let x := fineBoundary address
      let H := (preciseDiag (point x)).entropy
      let phi := phiBox (preciseDiag (point x))
      let delta := deficitBox (point x)
      src := src ++ s!"noncomputable def endpointCoordinate{i} : ℚ := {rq x}\n"
      src := src ++ s!"noncomputable def endpointValue{i} : EndpointCache := ⟨{boxLit H},{boxLit phi},{boxLit delta}⟩\n"
      src := src ++ s!"theorem endpointValue{i}_valid : endpointValue{i}.Valid endpointCoordinate{i} :=\n  checkEndpointCache_sound (by decide +kernel)\n"
    IO.FS.writeFile path (src ++ "end Frankl.CertificateFeature\n")
    IO.println s!"POINT PART {part}"
end Frankl.CertificateFeature

def main : IO Unit := Frankl.CertificateFeature.generate
