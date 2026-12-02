import Frankl.CertificateCoarseAddresses
import CertificateLiterals

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Frankl.CertificateFeature
open Frankl.Certificate

def featureAtomCount : ℕ := 13167
nat_records featureAtomTable "CertificateRanks/FeatureAtoms.bin" 12

def atomFirstRaw (atom : ℕ) : ℕ := atom &&& 4294967295
def atomEndRaw (atom : ℕ) : ℕ := (atom >>> 32) &&& 4294967295
def atomOwnerRaw (atom : ℕ) : ℕ := (atom >>> 64) &&& 4294967295
noncomputable def featureAtomAt (i : ℕ) : ℕ := featureAtomTable.get i
noncomputable def featureAtom (i : Fin featureAtomCount) : ℕ := featureAtomAt i.val
noncomputable def atomLeft (i : Fin featureAtomCount) : ℚ := fineBoundary (atomFirstRaw (featureAtom i))
noncomputable def atomRight (i : Fin featureAtomCount) : ℚ := fineBoundary (atomEndRaw (featureAtom i))
noncomputable def atomSpan (i : Fin featureAtomCount) : ℕ := atomFirstRaw (featureAtom i)/768
noncomputable def atomLower (i : Fin featureAtomCount) (j : Fin 11) : ℚ :=
  (unsignedAt (coarseRecordAt (atomOwnerRaw (featureAtom i))) j : ℚ)/10^7
noncomputable def atomUpper (i : Fin featureAtomCount) (j : Fin 11) : ℚ :=
  (unsignedAt (coarseRecordAt (atomOwnerRaw (featureAtom i)) >>> 352) j : ℚ)/10^7

def AtomValid (atom : ℕ) : Prop :=
  atomFirstRaw atom < atomEndRaw atom ∧ atomEndRaw atom ≤ 153600 ∧ atomOwnerRaw atom < 26161 ∧
  recordFirst (coarseRecordAt (atomOwnerRaw atom)) ≤ atomFirstRaw atom ∧
  atomEndRaw atom ≤ recordEnd (coarseRecordAt (atomOwnerRaw atom)) ∧
  atomFirstRaw atom/768 = (atomEndRaw atom-1)/768

noncomputable instance (atom : ℕ) : Decidable (AtomValid atom) := by
  unfold AtomValid
  exact inferInstance

theorem feature_atoms_valid_all : AllRecords AtomValid featureAtomTable := by
  decide +kernel

theorem featureAtom_valid (i : Fin featureAtomCount) : AtomValid (featureAtom i) :=
  feature_atoms_valid_all.get i.val

noncomputable def atomFirst (i : Fin featureAtomCount) : ℕ := atomFirstRaw (featureAtom i)
noncomputable def atomEnd (i : Fin featureAtomCount) : ℕ := atomEndRaw (featureAtom i)
noncomputable def atomOwner (i : Fin featureAtomCount) : Fin 26161 :=
  ⟨atomOwnerRaw (featureAtom i), (featureAtom_valid i).2.2.1⟩

theorem atomLower_eq (i : Fin featureAtomCount) (j : Fin 11) :
    atomLower i j = coarseLower (atomOwner i) j := rfl

theorem atomUpper_eq (i : Fin featureAtomCount) (j : Fin 11) :
    atomUpper i j = coarseUpper (atomOwner i) j := rfl


def HullContained (small big : ℕ) : Prop :=
  ∀ j : Fin 11, unsignedAt big j ≤ unsignedAt small j ∧
    unsignedAt (small >>> 352) j ≤ unsignedAt (big >>> 352) j

instance (small big : ℕ) : Decidable (HullContained small big) := by
  unfold HullContained
  exact inferInstance

end Frankl.CertificateFeature
