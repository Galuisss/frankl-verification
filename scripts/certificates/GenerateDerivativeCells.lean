import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.FeatureResidualBoxes

namespace Frankl.CertificateFeature
open Numerics Numerics.Box
private def rq (q : ℚ) : String := s!"(⟨{q.num},{q.den},by decide,by decide⟩ : ℚ)"
private def boxLit (B : Box) : String := match B with
  | none => "none"
  | some R => s!"(some ⟨{rq R.lo},{rq R.hi},by decide +kernel⟩)"
private def db (k : ℕ) (a b : ℚ) : Box :=
  if k==0 then residualFeatureSlopeBox a b
  else if k==1 then residualSlopeBox a b else (point 2).times (contactBox (endpoints a b))
def generate : IO Unit := do
  let raw ← IO.FS.readFile "certificates/derivative-cells.tsv"
  let rows := (raw.splitOn "\n").filter (fun s => !s.isEmpty)
  IO.FS.createDirAll "Frankl/CertificateDerivativeCells"
  for part in [:((rows.length+63)/64)] do
    let label := String.ofList (List.replicate (3-(toString part).length) '0') ++ toString part
    let path := s!"Frankl/CertificateDerivativeCells/Part{label}.lean"
    let mut src := "import Frankl.CertificateDerivativeCheck\n"
    if part≥2 then
      let prev := String.ofList (List.replicate (3-(toString (part-2)).length) '0') ++ toString (part-2)
      src := src ++ s!"import Frankl.CertificateDerivativeCells.Part{prev}\n"
    src := src ++ "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Frankl.CertificateFeature\nopen Frankl.Numerics\n"
    for row in (rows.drop (64*part)).take 64 do
      let r := (row.splitOn "\t").toArray
      let id := r[0]!.toNat!
      let k := r[1]!.toNat!
      let a : ℚ := (r[5]!.toInt!:ℚ)/(r[6]!.toNat!:ℚ)
      let b : ℚ := (r[7]!.toInt!:ℚ)/(r[8]!.toNat!:ℚ)
      let inc := r[9]! == "1"
      let B := db k a b
      src := src ++ s!"def derivativeCell{id} : Box := {boxLit B}\n"
      src := src ++ s!"theorem derivativeCell{id}_eq : derivativeCell{id}=derivativeBox ⟨{k},by decide⟩ {rq a} {rq b} :=\n  sameBox_eq (by decide +kernel)\n"
      src := src ++ s!"theorem derivativeCell{id}_sign : checkSlopeSign {inc} derivativeCell{id}=true := by decide +kernel\n"
    IO.FS.writeFile path (src ++ "end Frankl.CertificateFeature\n")
end Frankl.CertificateFeature

def main : IO Unit := Frankl.CertificateFeature.generate
