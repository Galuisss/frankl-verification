import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.CertificateComponentCheck
import Frankl.CertificateCoarseBoxes

/-! Native certificate generator. Every emitted equality is replayed by the kernel. -/
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
local infixl:65 " ⊞ " => Box.plus
local infixl:70 " ⊠ " => Box.times
local infixl:65 " ⊟ " => Box.minus
private def rq (q : ℚ) : String := s!"(⟨{q.num},{q.den},by decide,by decide⟩ : ℚ)"
private def boxLit (B : Box) : String := match B with
  | none => "none"
  | some R => s!"(some ⟨{rq R.lo},{rq R.hi},by decide +kernel⟩)"
private def u32 (bytes : ByteArray) (offset : ℕ) : ℕ := Id.run do
  let mut value := 0
  for j in [:4] do value := value ||| (bytes[offset+j]!.toNat <<< (8*j))
  return value
private def differenceBox (a b : ℚ) (H HC S : Box) (j k : ℕ) : Box :=
  let (p,F,d) := potentialRat j
  let (q,G,e) := potentialRat k
  let c := (a+b)/2
  let offset := -F+G+d*p-e*q
  let direct := point (p-q) ⊠ H ⊟ point (d-e) ⊠ endpoints a b ⊞ point offset
  let center := if 0<a ∧ b<1 then
    (point (p-q) ⊠ HC ⊟ point (d-e) ⊠ point c ⊞ point offset) ⊞
      (endpoints a b ⊟ point c) ⊠ (point (p-q) ⊠ S ⊟ point (d-e)) else none
  direct.both center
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
    if !(active.any (fun k => (differenceBox a b H HC S best k).zeroOrGreater)) then
      active := active.push best
    remaining := remaining.filter (fun j => j != best)
  return active.toList
private def cache (s : ℕ) (a b : ℚ) : FeatureCache :=
  let X := endpoints a b
  let phi := phiBox (accurateDiagRange a b)
  ⟨X.entropy.nonneg,(point ((a+b)/2)).entropy.nonneg,slopeBox X,phi,
    residualFeatureBox a b phi,improvementBox (calibratedPiece s) X phi⟩
private def activeValues (C : FeatureCache) (active : List ℕ) (s : ℕ) (a b : ℚ) : Array Box :=
  let X := endpoints a b
  let B := if onArc s then (arcGapBox a b).root else
    (C.phi ⊠ (C.D ⊞ point 2 ⊠ gainConstantBox ⊠ C.A)).root
  #[point 1,X,C.H,C.phi,C.D,earlyBox s X ⊞ point 8,
    activeLateBox active a b X C.H C.HC C.S ⊞ point 8,C.A,C.A ⊠ C.A,tableBox s X,B]
private def fits (B : Box) (lo hi : ℚ) : Bool := match B with
  | none => false
  | some R => decide (lo≤R.lo ∧ R.hi≤hi)
private def dependencies (s : ℕ) (js : List ℕ) : Array Bool := Id.run do
  let mut d := #[false,false,false,false,false,false]
  for j in js do
    if j==2 then d := d.set! 0 true
    if j==6 then
      d := d.set! 0 true
      d := d.set! 1 true
      d := d.set! 2 true
    if j==3 || j==4 || j==7 || j==8 || (j==10 && !(onArc s)) then d := d.set! 3 true
    if j==4 || (j==10 && !(onArc s)) then d := d.set! 4 true
    if j==7 || j==8 || (j==10 && !(onArc s)) then d := d.set! 5 true
  return d
private def componentType (atom s : ℕ) (a b : ℚ) (j : ℕ) : String :=
  s!"SpanFeatureComponent (atomOwner ⟨{atom},by decide⟩) {s} {rq a} {rq b} ⟨{j},by decide⟩"
structure Totals where
  nodes : ℕ := 0
  components : ℕ := 0
  fallbacks : ℕ := 0
  caches : ℕ := 0
  deriving Inhabited
private partial def visit (atom s : ℕ) (active : List ℕ) (a b : ℚ)
    (lower upper : Array ℚ) (left right depth address : ℕ) (needed : List ℕ)
    (out checks : IO.FS.Stream) (stats : IO.Ref Totals) : IO Unit := do
  let C := cache s a b
  let V := activeValues C active s a b
  let mut accepted : List ℕ := []
  let mut remaining : List ℕ := []
  let mut fallback := false
  for j in needed do
    if fits V[j]! lower[j]! upper[j]! then accepted := accepted ++ [j]
    else if j==6 && fits ((cachedFeatureBoxes C s a b)[6]!) lower[j]! upper[j]! then
      accepted := accepted ++ [j]
      fallback := true
    else remaining := remaining ++ [j]
  let n := s!"n{atom}_{depth}_{address}"
  if !accepted.isEmpty then
    let deps := dependencies s accepted
    let la := rq a
    let rb := rq b
    let p := s!"{n}p"
    let hp := if deps[3]! then boxLit C.phi else s!"phiBox (accurateDiagRange {la} {rb})"
    let vals := #[C.H,C.HC,C.S,C.phi,C.D,C.A]
    let raw := #[s!"(endpoints {la} {rb}).entropy.nonneg",s!"(point (({la}+{rb})/2)).entropy.nonneg",
      s!"slopeBox (endpoints {la} {rb})",p,s!"residualFeatureBox {la} {rb} {p}",
      s!"improvementBox (calibratedPiece {s}) (endpoints {la} {rb}) {p}"]
    let mut fields : Array String := #[]
    for i in [:6] do fields := fields.push (if i==3 then p else if deps[i]! then boxLit vals[i]! else raw[i]!)
    checks.putStrLn s!"def {p} : Box := {hp}"
    checks.putStrLn s!"def {n}c : FeatureCache := ⟨{String.intercalate "," fields.toList}⟩"
    let proofs := (List.range 6).map (fun i => if deps[i]! then "sameBox_eq (by decide +kernel)" else "rfl")
    checks.putStrLn s!"theorem {n}v : ({n}c).Valid {s} {la} {rb} := ⟨{String.intercalate "," proofs}⟩"
    for j in accepted do
      let useActive := j==6 && !fallback
      let nodes := if useActive then s!"activeNodes{s}" else "[]"
      let proof := if useActive then s!"(fun _ => activeSpan{s})" else "(by simp)"
      checks.putStrLn s!"theorem {n}t{j} : checkComponent {useActive} {n}c {nodes} {s} {la} {rb} ⟨{j},by decide⟩ (atomLower ⟨{atom},by decide⟩ ⟨{j},by decide⟩) (atomUpper ⟨{atom},by decide⟩ ⟨{j},by decide⟩)=true := by decide +kernel"
      out.putStrLn s!"private theorem {n}j{j} : {componentType atom s a b j} :=\n  checked_atom_component (useActive := {useActive}) (active := {nodes}) {n}v {proof} {n}t{j}"
    stats.modify fun t => {t with
      nodes := t.nodes+1
      components := t.components+accepted.length
      fallbacks := t.fallbacks+(if fallback then 1 else 0)
      caches := t.caches+(deps.toList.filter id).length}
  if !remaining.isEmpty then
    if depth ≥ 24 then throw (IO.userError s!"component replay exhausted atom {atom} depth {depth} features {remaining}")
    let indexed := left+1<right
    let midIndex := (left+right)/2
    let m := if indexed then fineBoundary midIndex else (a+b)/2
    let leftEnd := if indexed then midIndex else right
    let rightStart := if indexed then midIndex else left
    visit atom s active a m lower upper left leftEnd (depth+1) (2*address) remaining out checks stats
    visit atom s active m b lower upper rightStart right (depth+1) (2*address+1) remaining out checks stats
    for j in remaining do
      out.putStrLn s!"private theorem {n}j{j} : {componentType atom s a b j} :=\n  spanFeatureComponent_join n{atom}_{depth+1}_{2*address}j{j} n{atom}_{depth+1}_{2*address+1}j{j}"

def generateComponentReplay (first last : ℕ) (path checkPath : System.FilePath) : IO Unit := do
  let boxes ← IO.FS.readBinFile "Frankl/CertificateRanks/CoarseBoxes.bin"
  let atoms ← IO.FS.readBinFile "Frankl/CertificateRanks/FeatureAtoms.bin"
  let h ← IO.FS.Handle.mk (System.FilePath.mk (path.toString ++ ".tmp")) .write
  let out := IO.FS.Stream.ofHandle h
  let ch ← IO.FS.Handle.mk (System.FilePath.mk (checkPath.toString ++ ".tmp")) .write
  let checks := IO.FS.Stream.ofHandle ch
  let stats ← IO.mkRef ({} : Totals)
  let checkModule := (checkPath.toString.dropEnd 5).toString.replace "/" "."
  out.putStrLn s!"import Frankl.FeatureComponents\nimport Frankl.CertificateFeatureLift\nimport {checkModule}"
  checks.putStrLn "import Frankl.CertificateComponentCheck\nimport Frankl.CertificateFeatureAtoms\nimport Frankl.CertificateActiveNodes"
  let file := (path.toString.splitOn "/").getLast!
  let part := ((file.drop 4).toString.dropEnd 5).toString.toNat?
  if let some k := part then
    if k≥2 && k != 208 && k != 209 then
      let prev := String.ofList (List.replicate (3-(toString (k-2)).length) '0') ++ toString (k-2)
      out.putStrLn s!"import Frankl.CertificateFeatureReplay.Part{prev}"
      checks.putStrLn s!"import Frankl.CertificateFeatureChecks.Part{prev}"
  checks.putStrLn "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Frankl.CertificateFeature\nopen Frankl.Numerics Frankl.Numerics.Box"
  let s0 := (u32 atoms (12*first))/768
  let s1 := (u32 atoms (12*(last-1)))/768
  for g in [s0/4:s1/4+1] do out.putStrLn s!"import Frankl.CertificateActiveSets.Part{String.ofList (List.replicate (3-(toString g).length) '0')}{g}"
  out.putStrLn "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Frankl.CertificateFeature\nopen Frankl.Numerics Frankl.Numerics.Box"
  let mut prevSpan := 200
  let mut active : List ℕ := []
  for atom in [first:last] do
    let left := u32 atoms (12*atom)
    let right := u32 atoms (12*atom+4)
    let owner := u32 atoms (12*atom+8)
    let s := left/768
    if s != prevSpan then
      let a : ℚ := (s:ℚ)/200
      let b : ℚ := ((s:ℚ)+1)/200
      let X := endpoints a b
      active := findActive a b X.entropy.nonneg (point ((a+b)/2)).entropy.nonneg (slopeBox X)
      prevSpan := s
    let lower := (List.range 11).toArray.map (fun j => (u32 boxes (96*owner+4*j):ℚ)/10^7)
    let upper := (List.range 11).toArray.map (fun j => (u32 boxes (96*owner+44+4*j):ℚ)/10^7)
    let a := fineBoundary left
    let b := fineBoundary right
    visit atom s active a b lower upper left right 0 0 (List.range 11) out checks stats
    out.putStrLn s!"theorem atomReplay{atom} : Numerics.SpanFeatureBounds (atomOwner ⟨{atom},by decide⟩) (atomSpan ⟨{atom},by decide⟩) (atomLeft ⟨{atom},by decide⟩) (atomRight ⟨{atom},by decide⟩) := by"
    out.putStrLn s!"  have hs : atomSpan ⟨{atom},by decide⟩ = {s} := by decide +kernel\n  have hl : atomLeft ⟨{atom},by decide⟩ = {rq a} := by decide +kernel\n  have hr : atomRight ⟨{atom},by decide⟩ = {rq b} := by decide +kernel\n  rw [hs,hl,hr]\n  apply spanFeature_of_components\n  intro j\n  fin_cases j"
    for j in [:11] do out.putStrLn s!"  · exact n{atom}_0_0j{j}"
    if atom%32==0 then
      let t ← stats.get
      IO.println s!"atom {atom} nodes {t.nodes} components {t.components} caches {t.caches} fallbacks {t.fallbacks}"
      out.flush
      checks.flush
  out.putStrLn "end Frankl.CertificateFeature"
  checks.putStrLn "end Frankl.CertificateFeature"
  out.flush
  checks.flush
  IO.FS.rename (System.FilePath.mk (checkPath.toString ++ ".tmp")) checkPath
  IO.FS.rename (System.FilePath.mk (path.toString ++ ".tmp")) path
  let t ← stats.get
  IO.println s!"DONE {first} {last} nodes {t.nodes} components {t.components} caches {t.caches} fallbacks {t.fallbacks}"
end Frankl.CertificateFeature

def main (args : List String) : IO Unit := do
  if args[0]?.getD "" == "batch" then
    let first := (args[1]?.getD "0").toNat!
    let last := (args[2]?.getD "412").toNat!
    let chunk := (args[3]?.getD "32").toNat!
    IO.FS.createDirAll "Frankl/CertificateFeatureReplay"
    IO.FS.createDirAll "Frankl/CertificateFeatureChecks"
    for part in [first:last] do
      let label := String.ofList (List.replicate (3-(toString part).length) '0') ++ toString part
      let path := System.FilePath.mk s!"Frankl/CertificateFeatureReplay/Part{label}.lean"
      let checks := System.FilePath.mk s!"Frankl/CertificateFeatureChecks/Part{label}.lean"
      Frankl.CertificateFeature.generateComponentReplay (part*chunk) (min 13167 ((part+1)*chunk)) path checks
  else
    Frankl.CertificateFeature.generateComponentReplay ((args[0]?.getD "0").toNat!) ((args[1]?.getD "32").toNat!)
      (System.FilePath.mk (args[2]?.getD ".lake/ComponentReplay.lean"))
      (System.FilePath.mk (args[3]?.getD "Frankl/CertificateFeatureChecks/Probe.lean"))
