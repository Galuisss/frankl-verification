import Frankl.CertificateFeatureCache
import Frankl.FeatureResidualBoxes

/-! Exact point caches shared by the D, W and G endpoint certificates. -/
namespace Frankl.CertificateFeature
open Numerics Numerics.Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

/-- One entropy enclosure and the two logarithms used by the diagonal deficit. -/
structure EndpointEntropyCache where
  Hdiag : Box
  logPlus : Box
  logMinus : Box

def EndpointEntropyCache.Valid (C : EndpointEntropyCache) (x : ℚ) : Prop :=
  C.Hdiag=(preciseDiag (point x)).entropy ∧
  C.logPlus=(point 1 ⊞ point x).logarithm ∧
  C.logMinus=(point 1 ⊟ point x).logarithm

def checkEndpointEntropyCache (C : EndpointEntropyCache) (x : ℚ) : Bool :=
  sameBox C.Hdiag (preciseDiag (point x)).entropy &&
  sameBox C.logPlus (point 1 ⊞ point x).logarithm &&
  sameBox C.logMinus (point 1 ⊟ point x).logarithm

theorem checkEndpointEntropyCache_sound {C : EndpointEntropyCache} {x : ℚ}
    (h : checkEndpointEntropyCache C x=true) : C.Valid x := by
  simp only [checkEndpointEntropyCache,Bool.and_eq_true_iff] at h
  exact ⟨sameBox_eq h.1.1,sameBox_eq h.1.2,sameBox_eq h.2⟩

def EndpointEntropyCache.phi (C : EndpointEntropyCache) : Box :=
  (C.Hdiag ⊠ logTwoBox.inverse).root.both unitInterval

def EndpointEntropyCache.deficit (C : EndpointEntropyCache) (x : ℚ) : Box :=
  let v := point 1 ⊟ point x
  let w := point 1 ⊞ point x
  v ⊠ (w ⊠ C.logPlus ⊞ v ⊠ C.logMinus)

theorem EndpointEntropyCache.phi_eq {C : EndpointEntropyCache} {x : ℚ}
    (h : C.Valid x) : C.phi=phiBox (preciseDiag (point x)) := by
  unfold EndpointEntropyCache.phi phiBox
  rw [h.1]

theorem EndpointEntropyCache.deficit_eq {C : EndpointEntropyCache} {x : ℚ}
    (h : C.Valid x) : C.deficit x=deficitBox (point x) := by
  unfold EndpointEntropyCache.deficit deficitBox
  rw [h.2.1,h.2.2]

/-- Literal point values; the second and third fields are shared by all outputs. -/
structure EndpointCache where
  Hdiag : Box
  phi : Box
  deficit : Box

def EndpointCache.Valid (C : EndpointCache) (x : ℚ) : Prop :=
  C.Hdiag=(preciseDiag (point x)).entropy ∧
  C.phi=(C.Hdiag ⊠ logTwoBox.inverse).root.both unitInterval ∧
  C.deficit=deficitBox (point x)

/-- The phi check uses the already certified entropy literal. -/
def checkEndpointCache (C : EndpointCache) (x : ℚ) : Bool :=
  sameBox C.Hdiag (preciseDiag (point x)).entropy &&
  sameBox C.phi ((C.Hdiag ⊠ logTwoBox.inverse).root.both unitInterval) &&
  sameBox C.deficit (deficitBox (point x))

theorem checkEndpointCache_sound {C : EndpointCache} {x : ℚ}
    (h : checkEndpointCache C x=true) : C.Valid x := by
  simp only [checkEndpointCache,Bool.and_eq_true_iff] at h
  exact ⟨sameBox_eq h.1.1,sameBox_eq h.1.2,sameBox_eq h.2⟩

/-- A primitive cache can supply the point values without another log computation. -/
def EndpointEntropyCache.values (C : EndpointEntropyCache) (x : ℚ) : EndpointCache :=
  ⟨C.Hdiag,C.phi,C.deficit x⟩

theorem EndpointEntropyCache.values_valid {C : EndpointEntropyCache} {x : ℚ}
    (h : C.Valid x) : (C.values x).Valid x :=
  ⟨h.1,rfl,C.deficit_eq h⟩

/-- Check literal derived values against a certified primitive cache. -/
def checkEndpointDerived (P : EndpointEntropyCache) (C : EndpointCache) (x : ℚ) : Bool :=
  sameBox C.Hdiag P.Hdiag && sameBox C.phi P.phi && sameBox C.deficit (P.deficit x)

theorem checkEndpointDerived_sound {P : EndpointEntropyCache} {C : EndpointCache} {x : ℚ}
    (hP : P.Valid x) (h : checkEndpointDerived P C x=true) : C.Valid x := by
  simp only [checkEndpointDerived,Bool.and_eq_true_iff] at h
  have hH := sameBox_eq h.1.1
  have hPhi := sameBox_eq h.1.2
  have hDelta := sameBox_eq h.2
  refine ⟨hH.trans hP.1,?_,hDelta.trans (P.deficit_eq hP)⟩
  rw [hPhi,hH]
  rfl

theorem EndpointCache.phi_eq {C : EndpointCache} {x : ℚ}
    (h : C.Valid x) : C.phi=phiBox (preciseDiag (point x)) := by
  rw [h.2.1,h.1]
  rfl

theorem EndpointCache.deficit_eq {C : EndpointCache} {x : ℚ}
    (h : C.Valid x) : C.deficit=deficitBox (point x) := h.2.2

def cachedD (C : EndpointCache) : Box :=
  (gainConstantBox ⊠ C.phi ⊟ C.deficit ⊠ C.phi.inverse).nonneg

def cachedW (C : EndpointCache) : Box := qBox ⊠ C.Hdiag ⊟ C.deficit

def cachedG (C : EndpointCache) : Box := gainConstantBox ⊟ C.deficit

theorem cachedD_eq {C : EndpointCache} {x : ℚ} (h : C.Valid x) :
    cachedD C=residualFeatureValueBox x := by
  unfold cachedD residualFeatureValueBox
  rw [C.phi_eq h,C.deficit_eq h]

theorem cachedW_eq {C : EndpointCache} {x : ℚ} (h : C.Valid x) :
    cachedW C=valueBox (point x) (preciseDiag (point x)) := by
  unfold cachedW valueBox
  rw [h.1,C.deficit_eq h]

theorem cachedG_eq {C : EndpointCache} {x : ℚ} (h : C.Valid x) :
    cachedG C=gainConstantBox ⊟ deficitBox (point x) := by
  unfold cachedG
  rw [C.deficit_eq h]

end Frankl.CertificateFeature
