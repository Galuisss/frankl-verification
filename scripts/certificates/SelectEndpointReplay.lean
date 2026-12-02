import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.CertificateEndpointCache
import Frankl.CertificateCoarseBoxes
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
private def u32 (bytes : ByteArray) (offset : ℕ) : ℕ := Id.run do
  let mut value := 0
  for j in [:4] do value := value ||| (bytes[offset+j]!.toNat <<< (8*j))
  return value
private def pointValue (x : ℚ) : EndpointCache :=
  let H := (preciseDiag (point x)).entropy
  ⟨H,phiBox (preciseDiag (point x)),deficitBox (point x)⟩
def select : IO Unit := do
  let rows := ((← IO.FS.readFile "certificates/atom-derivative-regions.tsv").splitOn "\n").filter (fun s => !s.isEmpty)
  let atoms ← IO.FS.readBinFile "Frankl/CertificateRanks/FeatureAtoms.bin"
  let boxes ← IO.FS.readBinFile "Frankl/CertificateRanks/CoarseBoxes.bin"
  let out ← IO.FS.Handle.mk "certificates/endpoint-selection.tsv" .write
  let mut dCount := 0
  let mut bCount := 0
  for row in rows do
    let r := (row.splitOn "\t").toArray
    let atom := r[0]!.toNat!
    let owner := u32 atoms (12*atom+8)
    let a := fineBoundary (u32 atoms (12*atom))
    let b := fineBoundary (u32 atoms (12*atom+4))
    let A := pointValue a
    let B := pointValue b
    let dlo : ℚ := (u32 boxes (96*owner+4*4):ℚ)/10^7
    let dhi : ℚ := (u32 boxes (96*owner+44+4*4):ℚ)/10^7
    let blo : ℚ := (u32 boxes (96*owner+4*10):ℚ)/10^7
    let bhi : ℚ := (u32 boxes (96*owner+44+4*10):ℚ)/10^7
    let d := atom≥64 && r[1]! != "-1" &&
      checkResidualBox (endpointHull (r[2]! == "1") (cachedD A) (cachedD B)) dlo dhi
    let W := if r[4]! == "1" then cachedW A else cachedG A
    let V := if r[4]! == "1" then cachedW B else cachedG B
    let bb := atom≥64 && r[3]! != "-1" &&
      checkResidualBox (endpointHull (r[5]! == "1") W.root V.root) blo bhi
    if d then dCount := dCount+1
    if bb then bCount := bCount+1
    out.putStrLn s!"{row}\t{if d then 1 else 0}\t{if bb then 1 else 0}"
  IO.println s!"SELECTED D {dCount} B {bCount}"
end Frankl.CertificateFeature

def main : IO Unit := Frankl.CertificateFeature.select
