import Frankl.CertificateFeatureCache

/-! Numeric component checks for certificate shards. -/
namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
local infixl:65 " ⊞ " => Box.plus
local infixl:70 " ⊠ " => Box.times

def activeLateBox (active : List ℕ) (a b : ℚ) (X H HC S : Box) : Box :=
  minPrefix (fun j => cachedLateCandidate a b X H HC S active[j]!) (active.length-1)

/-- The cached feature evaluator with an already certified active potential list. -/
def activeFeatureBoxes (C : FeatureCache) (active : List ℕ) (s : ℕ) (a b : ℚ) : Array Box :=
  let X := endpoints a b
  let B := if onArc s then (arcGapBox a b).root else
    (C.phi ⊠ (C.D ⊞ point 2 ⊠ gainConstantBox ⊠ C.A)).root
  #[point 1,X,C.H,C.phi,C.D,earlyBox s X ⊞ point 8,
    activeLateBox active a b X C.H C.HC C.S ⊞ point 8,C.A,C.A ⊠ C.A,tableBox s X,B]

def componentBox (useActive : Bool) (C : FeatureCache) (active : List ℕ) (s : ℕ)
    (a b : ℚ) (j : Fin 11) : Box :=
  if useActive then (activeFeatureBoxes C active s a b)[j.val]!
  else (cachedFeatureBoxes C s a b)[j.val]!

def checkComponent (useActive : Bool) (C : FeatureCache) (active : List ℕ) (s : ℕ)
    (a b : ℚ) (j : Fin 11) (lower upper : ℚ) : Bool :=
  decide (OnSpan s a b) && match componentBox useActive C active s a b j with
    | none => false
    | some R => decide (lower ≤ R.lo ∧ R.hi ≤ upper)

end Frankl.CertificateFeature
