import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.FeatureResidualBoxes
import Frankl.CertificateCoarseBoxes
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
private def u32 (bytes : ByteArray) (offset : ℕ) : ℕ := Id.run do
  let mut value := 0
  for j in [:4] do value := value ||| (bytes[offset+j]!.toNat <<< (8*j))
  return value
private def slope (kind : ℕ) (a b : ℚ) : Box :=
  if kind==0 then residualFeatureSlopeBox a b
  else if kind==1 then residualSlopeBox a b else contactBox (endpoints a b)
private def orientation (I : Box) : Option Bool := match I with
  | none => none
  | some R => if 0≤R.lo then some true else if R.hi≤0 then some false else none
structure Region where
  a : ℚ
  b : ℚ
  increasing : Bool
  deriving Inhabited
structure TreeResult where
  sign : Option Bool
  regions : List Region
  cells : ℕ
  unknown : ℕ
  deriving Inhabited
private partial def visit (kind span depth address maxDepth : ℕ) (a b : ℚ)
    (out : IO.FS.Handle) : IO TreeResult := do
  let S := slope kind a b
  if let some inc := orientation S then
    out.putStrLn s!"L {kind} {span} {depth} {address} {a.num} {a.den} {b.num} {b.den} {inc}"
    return ⟨some inc,[⟨a,b,inc⟩],1,0⟩
  if depth≥maxDepth then
    out.putStrLn s!"U {kind} {span} {depth} {address} {a.num} {a.den} {b.num} {b.den}"
    return ⟨none,[],0,1⟩
  let m := (a+b)/2
  let l ← visit kind span (depth+1) (2*address) maxDepth a m out
  let r ← visit kind span (depth+1) (2*address+1) maxDepth m b out
  let sig := if l.sign==r.sign then l.sign else none
  let regions := match sig with
    | some inc => [⟨a,b,inc⟩]
    | none => l.regions++r.regions
  return ⟨sig,regions,l.cells+r.cells,l.unknown+r.unknown⟩
private def required (kind span : ℕ) : Bool :=
  if kind==0 then true else if kind==1 then span<80 || 139≤span else 114≤span && span<139
def survey (maxDepth : ℕ) (path : String) : IO Unit := do
  let atoms ← IO.FS.readBinFile "Frankl/CertificateRanks/FeatureAtoms.bin"
  let out ← IO.FS.Handle.mk path .write
  let mut all : Array (List Region) := #[]
  for kind in [:3] do
    let mut regions : List Region := []
    let mut cells := 0
    let mut unknown := 0
    for s in [:200] do
      if required kind s then
        let r ← visit kind s 0 0 maxDepth ((s:ℚ)/200) (((s:ℚ)+1)/200) out
        regions := regions++r.regions
        cells := cells+r.cells
        unknown := unknown+r.unknown
    all := all.push regions
    IO.println s!"TREE kind {kind} cells {cells} unknown {unknown} regions {regions.length}"
  let mut d := 0
  let mut w := 0
  let mut k := 0
  let mut missedD : List ℕ := []
  let mut missedB : List ℕ := []
  for atom in [:13167] do
    let left := u32 atoms (12*atom)
    let right := u32 atoms (12*atom+4)
    let a := fineBoundary left
    let b := fineBoundary right
    let span := left/768
    if all[0]!.any (fun R => R.a≤a && b≤R.b) then d := d+1 else missedD := atom::missedD
    if required 1 span then
      if all[1]!.any (fun R => R.a≤a && b≤R.b) then w := w+1 else missedB := atom::missedB
    if required 2 span then
      if all[2]!.any (fun R => R.a≤a && b≤R.b) then k := k+1 else missedB := atom::missedB
  IO.println s!"COVER d {d} baseline {w} arc {k} missedD {missedD.reverse} missedB {missedB.reverse}"
end Frankl.CertificateFeature

def main (args : List String) : IO Unit := do
  Frankl.CertificateFeature.survey ((args[0]?.getD "16").toNat!) (args[1]?.getD ".lake/feature-derivatives.txt")
