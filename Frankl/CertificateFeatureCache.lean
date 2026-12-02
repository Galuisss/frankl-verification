import Frankl.CertificateFeatureEval

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

/-- Values shared between interval expressions during exact kernel replay. -/
structure FeatureCache where
  H : Box
  HC : Box
  S : Box
  phi : Box
  D : Box
  A : Box

/-- Equality of the rational endpoints, with no comparison of proof fields. -/
def sameBox (I J : Box) : Bool :=
  match I,J with
  | none,none => true
  | some R,some S => decide (R.lo=S.lo ∧ R.hi=S.hi)
  | _,_ => false

theorem sameBox_eq {I J : Box} (h : sameBox I J=true) : I=J := by
  cases I with
  | none => cases J <;> simp_all [sameBox]
  | some R =>
    cases J with
    | none => simp [sameBox] at h
    | some S =>
      have H := of_decide_eq_true h
      congr 1
      cases R
      cases S
      simp_all [sameBox]

def FeatureCache.Valid (C : FeatureCache) (s : ℕ) (a b : ℚ) : Prop :=
  C.H=(endpoints a b).entropy.nonneg ∧
  C.HC=(point ((a+b)/2)).entropy.nonneg ∧
  C.S=slopeBox (endpoints a b) ∧
  C.phi=phiBox (accurateDiagRange a b) ∧
  C.D=residualFeatureBox a b C.phi ∧
  C.A=improvementBox (calibratedPiece s) (endpoints a b) C.phi

def checkCache (C : FeatureCache) (s : ℕ) (a b : ℚ) : Bool :=
  sameBox C.H (endpoints a b).entropy.nonneg &&
  sameBox C.HC (point ((a+b)/2)).entropy.nonneg &&
  sameBox C.S (slopeBox (endpoints a b)) &&
  sameBox C.phi (phiBox (accurateDiagRange a b)) &&
  sameBox C.D (residualFeatureBox a b C.phi) &&
  sameBox C.A (improvementBox (calibratedPiece s) (endpoints a b) C.phi)

theorem checkCache_sound {C : FeatureCache} {s : ℕ} {a b : ℚ}
    (h : checkCache C s a b=true) : C.Valid s a b := by
  simp only [checkCache,Bool.and_eq_true_iff] at h
  exact ⟨sameBox_eq h.1.1.1.1.1,sameBox_eq h.1.1.1.1.2,sameBox_eq h.1.1.1.2,
    sameBox_eq h.1.1.2,sameBox_eq h.1.2,sameBox_eq h.2⟩

def cachedLateCandidate (a b : ℚ) (X H HC S : Box) (j : ℕ) : Box :=
  let c := (a+b)/2
  let (p,F,k) := potentialRat j
  let factor := point p ⊟ meanBox
  let direct := factor ⊠ H ⊟ point F ⊟ point k ⊠ (X ⊟ point p)
  let center := if 0<a ∧ b<1 then
    (factor ⊠ HC ⊟ point F ⊟ point k ⊠ (point c ⊟ point p)) ⊞
      (X ⊟ point c) ⊠ (factor ⊠ S ⊟ point k) else none
  direct.both center

def cachedLateBox (a b : ℚ) (X H HC S : Box) :=
  minPrefix (cachedLateCandidate a b X H HC S) 38

theorem cachedLateBox_eq (a b : ℚ) (X H : Box) :
    cachedLateBox a b X H (point ((a+b)/2)).entropy.nonneg (slopeBox X) = lateBox a b X H := rfl

def cachedFeatureBoxes (C : FeatureCache) (s : ℕ) (a b : ℚ) : Array Box :=
  let X := endpoints a b
  let B := if onArc s then (arcGapBox a b).root else
    (C.phi ⊠ (C.D ⊞ point 2 ⊠ gainConstantBox ⊠ C.A)).root
  #[point 1,X,C.H,C.phi,C.D,earlyBox s X ⊞ point 8,
    cachedLateBox a b X C.H C.HC C.S ⊞ point 8,C.A,C.A ⊠ C.A,tableBox s X,B]

theorem cachedFeatureBoxes_eq {C : FeatureCache} {s : ℕ} {a b : ℚ}
    (h : C.Valid s a b) : cachedFeatureBoxes C s a b=featureBoxes s a b := by
  rcases h with ⟨hh,hc,hs,hp,hd,ha⟩
  unfold cachedFeatureBoxes
  rw [hh,hc,hs,hd,ha,hp]
  rfl

def checkCachedFeatureBounds (C : FeatureCache) (s : ℕ) (a b : ℚ)
    (lower upper : Fin 11 → ℚ) : Bool :=
  decide (OnSpan s a b) && checkVector (cachedFeatureBoxes C s a b) lower upper

theorem checkCachedFeatureBounds_eq {C : FeatureCache} {s : ℕ} {a b : ℚ}
    (h : C.Valid s a b) (lower upper : Fin 11 → ℚ) :
    checkCachedFeatureBounds C s a b lower upper=checkFeatureBounds s a b lower upper := by
  simp only [checkCachedFeatureBounds,checkFeatureBounds,cachedFeatureBoxes_eq h]

end Frankl.CertificateFeature
