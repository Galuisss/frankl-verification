import Frankl.CertificateFeatureLift

namespace Frankl.CertificateFeature
open Certificate

nat_records featureTreeTable "CertificateRanks/FeatureTree.bin" 8

def treeCodes (row : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if row &&& 65535 = 0 then [] else
      ((row &&& 65535)-1)::treeCodes (row >>> 16) n

noncomputable def treeStart (child : ℕ) : ℕ :=
  if child%2=0 then atomFirstRaw (featureAtomAt (child/2))
  else recordFirst (coarseRecordAt (child/2))
noncomputable def treeEnd (child : ℕ) : ℕ :=
  if child%2=0 then atomEndRaw (featureAtomAt (child/2))
  else recordEnd (coarseRecordAt (child/2))
noncomputable def treeWidth (i : ℕ) := recordEnd (coarseRecordAt i) - recordFirst (coarseRecordAt i)

def TreeEdge (p c : ℕ) : Prop :=
  if c%2=0 then c/2<featureAtomCount ∧ atomOwnerRaw (featureAtomAt (c/2)) = p
  else c/2<26161 ∧ treeWidth (c/2) < treeWidth p ∧ HullContained (coarseRecordAt (c/2)) (coarseRecordAt p)

noncomputable instance (p c : ℕ) : Decidable (TreeEdge p c) := by
  unfold TreeEdge
  split <;> infer_instance

def TreePieces (parent : ℕ) : ℕ → List ℕ → Prop
  | left,[] => left = recordEnd (coarseRecordAt parent)
  | left,c::cs => treeStart c=left ∧ TreeEdge parent c ∧ TreePieces parent (treeEnd c) cs

noncomputable instance (p left : ℕ) (cs : List ℕ) : Decidable (TreePieces p left cs) := by
  induction cs generalizing left with
  | nil => exact inferInstanceAs (Decidable (left = recordEnd (coarseRecordAt p)))
  | cons c cs ih => exact inferInstanceAs
      (Decidable (treeStart c=left ∧ TreeEdge p c ∧ TreePieces p (treeEnd c) cs))

noncomputable def TreeLocal (i : ℕ) : Prop :=
  TreePieces i (recordFirst (coarseRecordAt i)) (treeCodes (featureTreeTable.get i) 4)

noncomputable instance (i : ℕ) : Decidable (TreeLocal i) := by unfold TreeLocal; infer_instance

end Frankl.CertificateFeature
