import Frankl.CertificateLateSubset

/-! Emit exact cached inputs and active-node proofs for a range of original spans.
Run with `lake env lean --run scripts/certificates/GenerateActiveSets.lean first last output`. -/
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
private def rq (q : ℚ) : String := s!"(⟨{q.num},{q.den},by decide,by decide⟩ : ℚ)"
private def boxLit (B : Box) : String := match B with
  | none => "none"
  | some R => s!"(some ⟨{rq R.lo},{rq R.hi},by decide +kernel⟩)"
private def findActive (a b : ℚ) (H HC S : Box) : List ℕ := Id.run do
  let c := (a+b)/2
  let mut remaining := (List.range 39).toArray
  let mut active : Array ℕ := #[]
  while remaining.size>0 do
    let mut best := remaining[0]!
    let mut bestVal : ℚ := 10^10
    for j in remaining do
      let (p,F,k) := potentialRat j
      let v := match HC with | none => 0 | some R => (p-(6171147400332022/10^16))*((R.lo+R.hi)/2)-F-k*(c-p)
      if v<bestVal then
        bestVal := v
        best := j
    if !(active.any (fun k => (lateDifferenceBox a b H HC S best k).zeroOrGreater)) then
      active := active.push best
    remaining := remaining.filter (fun j => j != best)
  return active.toList

def generateActiveSets (first last : ℕ) (path : String) : IO Unit := do
  let mut src := "import Frankl.CertificateLateSubset\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Frankl.CertificateFeature\nopen Frankl.Numerics.Box\n"
  for s in [first:last] do
    let a := (s:ℚ)/200
    let b := ((s:ℚ)+1)/200
    let X := endpoints a b
    let H := X.entropy.nonneg
    let HC := (point ((a+b)/2)).entropy.nonneg
    let S := slopeBox X
    let active := findActive a b H HC S
    src := src ++ s!"def wideInputs{s} : LateInputs := ⟨{boxLit H},{boxLit HC},{boxLit S}⟩\n"
    src := src ++ s!"def activeNodes{s} : List ℕ := {active}\n"
    src := src ++ s!"theorem wideInputs{s}_valid : (wideInputs{s}).Valid {s} := checkLateInputs_sound (by decide +kernel)\n"
    src := src ++ s!"theorem activeSpan{s} : ActiveValid {s} activeNodes{s} := checkActive_sound wideInputs{s}_valid (by decide) (by decide +kernel)\n"
  IO.FS.writeFile path (src ++ "end Frankl.CertificateFeature\n")
end Frankl.CertificateFeature

def main (args : List String) : IO Unit := do
  Frankl.CertificateFeature.generateActiveSets ((args[0]?.getD "0").toNat!) ((args[1]?.getD "200").toNat!)
    (args[2]?.getD ".lake/feature-benchmark/ActiveSets.lean")
