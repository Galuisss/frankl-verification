import Frankl.CertificatePotentialBoxes

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Real Finset
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times
noncomputable section

def lateNode (j : ℕ) (x : ℝ) :=
  (potentialX j-baselineMean)*binEntropy x-potentialF j-potentialK j*(x-potentialX j)

theorem lateCandidate_sound {a b : ℚ} {X H : Box} {x : ℝ}
    (hx : X.Holds x) (hh : H.Holds (binEntropy x))
    (hwindow : ∀ t : ℝ, (a:ℝ) ≤ t ∧ t ≤ (b:ℝ) → X.Holds t)
    (hab : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ)) (j : ℕ) :
    (lateCandidate a b X H j).Holds (lateNode j x) := by
  have hfactor := (holds_point (potentialRat j).1).minus meanBox_sound
  have hdirect := ((hfactor.times hh).minus (holds_point (potentialRat j).2.1)).minus
    ((holds_point (potentialRat j).2.2).times (hx.minus (holds_point (potentialRat j).1)))
  unfold lateCandidate
  dsimp only
  apply Holds.both
  · simpa only [lateNode,potentialRat_x,potentialRat_f,potentialRat_k] using hdirect
  · split_ifs with hp
    · let c := (a+b)/2
      have ha : (0:ℝ)<a := by exact_mod_cast hp.1
      have hb : (b:ℝ)<1 := by exact_mod_cast hp.2
      have hc : (c:ℝ) ∈ Set.Icc (a:ℝ) b := by
        dsimp [c]; push_cast; constructor <;> linarith [hab.1,hab.2]
      have hcu : (c:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le.trans hc.1,hc.2.trans hb.le⟩
      have hHC := ((holds_point c).entropy hcu).nonneg (binEntropy_nonneg hcu.1 hcu.2)
      have hder (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) :
          HasDerivAt (lateNode j) ((potentialX j-baselineMean)*logSlope t-potentialK j) t := by
        have ht0 := ha.trans_le ht.1
        have ht1 := ht.2.trans_lt hb
        convert (((hasDerivAt_binEntropy ht0.ne' ht1.ne).const_mul (potentialX j-baselineMean)).sub_const
          (potentialF j)).sub (((hasDerivAt_id t).sub_const (potentialX j)).const_mul (potentialK j)) using 1 <;>
          (try funext y) <;> (try simp only [lateNode,Pi.sub_apply,id_eq,logSlope]) <;> ring
      obtain ⟨t,ht,he⟩ := centered_formula hc hab hder
      have htS := slopeBox_sound (hwindow t ht)
      have hcenter := ((hfactor.times hHC).minus (holds_point (potentialRat j).2.1)).minus
        ((holds_point (potentialRat j).2.2).times ((holds_point c).minus (holds_point (potentialRat j).1)))
      have H := hcenter.plus ((hx.minus (holds_point c)).times
        ((hfactor.times htS).minus (holds_point (potentialRat j).2.2)))
      rw [he]
      simpa only [potentialRat_x,potentialRat_f,potentialRat_k,lateNode] using H
    · trivial

theorem minPrefix_sound (f : ℕ → Box) (g : ℕ → ℝ) (n : ℕ)
    (hf : ∀ j ≤ n, (f j).Holds (g j)) :
    (minPrefix f n).Holds ((range (n+1)).inf' ⟨0,mem_range.mpr (by omega)⟩ g) := by
  induction n with
  | zero => simpa [minPrefix] using hf 0 (by omega)
  | succ n ih =>
    have H := (ih (fun j hj => hf j (by omega))).minimum (hf (n+1) (by omega))
    have he : (range (n+1+1)).inf' ⟨0,mem_range.mpr (by omega)⟩ g =
        min ((range (n+1)).inf' ⟨0,mem_range.mpr (by omega)⟩ g) (g (n+1)) := by
      calc
        _ = (insert (n+1) (range (n+1))).inf' (insert_nonempty _ _) g :=
          inf'_congr _ (Finset.range_add_one (n := n+1)) (fun _ _ => rfl)
        _ = _ := by
          rw [inf'_insert ⟨0,mem_range.mpr (by omega)⟩]
          exact min_comm _ _
    rw [he]
    exact H

theorem lateBox_sound {a b : ℚ} {x : ℝ} (hx : Certificate.Encloses a b x)
    {H : Box} (hh : H.Holds (binEntropy x)) :
    (lateBox a b (endpoints a b) H).Holds (latePotential x) := by
  have H := minPrefix_sound (lateCandidate a b (endpoints a b) H) (fun j => lateNode j x) 38
    (fun j _ => lateCandidate_sound (holds_endpoints hx) hh (fun _ ht => holds_endpoints ht) hx j)
  have hid : (range 39).inf' ⟨0,by decide⟩ (fun j => lateNode j x) = latePotential x := by
    apply le_antisymm
    · unfold latePotential
      apply le_inf'
      intro j _
      exact inf'_le _ (mem_range.mpr j.isLt)
    · apply le_inf'
      intro j hj
      exact late_le_nodes ⟨j,mem_range.mp hj⟩ x
  rw [←hid]
  exact H

end
end Frankl.CertificateFeature
