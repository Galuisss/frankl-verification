import Frankl.FeatureBoxes
import Frankl.CertificatePotentialData
import Frankl.CertificateNodeData

namespace Frankl.CertificateFeature
open Certificate Numerics Numerics.Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def potentialIndex (span : ℕ) : ℕ :=
  (potentialData.takeWhile fun row => decide (row.1 ≤ span)).length-1

def tableIndex (span : ℕ) : ℕ :=
  (nodeData.takeWhile fun row => decide (row.1 ≤ span)).length-1

def potentialRat (j : ℕ) : ℚ × ℚ × ℚ :=
  let row := potentialData[j]!
  ((row.1 : ℚ)/200,(row.2.1 : ℚ)/10^7,(row.2.2 : ℚ)/10^7)

def tableRat (j : ℕ) : ℚ × ℚ :=
  let row := nodeData[j]!
  ((row.1 : ℚ)/200,(row.2.2 : ℚ)/10^7)

def calibratedPiece (span : ℕ) : Piece :=
  if 80 ≤ span ∧ span < 100 then .linear
  else if 100 ≤ span ∧ span < 134 then .circle else .baseline

def onArc (span : ℕ) : Bool := decide (114 ≤ span ∧ span < 139)

def earlyBox (span : ℕ) (X : Box) : Box :=
  let j := potentialIndex span
  let (a,F,k) := potentialRat j
  let (b,G,l) := potentialRat (j+1)
  let V := (X ⊟ point a) ⊠ (point (b-a)).inverse
  let delta := G-F
  let curvature := (b-a)*(k-l)
  let direct := point F ⊞ V ⊠ point delta ⊞ (V ⊠ (point 1 ⊟ V)) ⊠ point curvature
  match V with
  | none => direct
  | some R =>
      let c := (R.lo+R.hi)/2
      let center := point (F+c*delta+c*(1-c)*curvature)
      let slope := point delta ⊞ point curvature ⊠ (point 1 ⊟ V ⊟ point c)
      direct.both (center ⊞ (V ⊟ point c) ⊠ slope)

def tableBox (span : ℕ) (X : Box) : Box :=
  let j := tableIndex span
  let (a,F) := tableRat j
  let (b,G) := tableRat (j+1)
  let V := (X ⊟ point a) ⊠ (point (b-a)).inverse
  point F ⊞ V ⊠ point (G-F)

def lateCandidate (a b : ℚ) (X H : Box) (j : ℕ) : Box :=
  let c := (a+b)/2
  let HC := (point c).entropy.nonneg
  let S := slopeBox X
  let (p,F,k) := potentialRat j
  let factor := point p ⊟ meanBox
  let direct := factor ⊠ H ⊟ point F ⊟ point k ⊠ (X ⊟ point p)
  let center := if 0<a ∧ b<1 then
    (factor ⊠ HC ⊟ point F ⊟ point k ⊠ (point c ⊟ point p)) ⊞
      (X ⊟ point c) ⊠ (factor ⊠ S ⊟ point k) else none
  direct.both center

/-- The ordered minimum of candidates numbered zero through n. -/
def minPrefix (f : ℕ → Box) : ℕ → Box
  | 0 => f 0
  | n+1 => (minPrefix f n).minimum (f (n+1))

def lateBox (a b : ℚ) (X H : Box) : Box :=
  minPrefix (lateCandidate a b X H) 38

/-- The eleven feature enclosures on one original span, including its one-sided boundary values. -/
def featureBoxes (span : ℕ) (a b : ℚ) : Array Box := Id.run do
  let X := endpoints a b
  let H := X.entropy.nonneg
  let Φ := phiBox (accurateDiagRange a b)
  let D := residualFeatureBox a b Φ
  let A := improvementBox (calibratedPiece span) X Φ
  let B := if onArc span then (arcGapBox a b).root else
    (Φ ⊠ (D ⊞ point 2 ⊠ gainConstantBox ⊠ A)).root
  return #[point 1,X,H,Φ,D,earlyBox span X ⊞ point 8,lateBox a b X H ⊞ point 8,
    A,A ⊠ A,tableBox span X,B]

/-- Componentwise containment in a proposed rational feature hull. -/
def checkVector (values : Array Box) (lower upper : Fin 11 → ℚ) : Bool :=
  (List.finRange 11).all fun j => match values[j.val]! with
    | none => false
    | some R => decide (lower j ≤ R.lo ∧ R.hi ≤ upper j)

abbrev OnSpan (span : ℕ) (a b : ℚ) : Prop :=
  span < 200 ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    (span : ℚ)/200 ≤ a ∧ b ≤ ((span+1 : ℕ) : ℚ)/200

/-- Finite acceptance predicate used both by the pilot and by kernel replay. -/
def checkFeatureBounds (span : ℕ) (a b : ℚ) (lower upper : Fin 11 → ℚ) : Bool :=
  let values := featureBoxes span a b
  decide (OnSpan span a b) && checkVector values lower upper

end Frankl.CertificateFeature
