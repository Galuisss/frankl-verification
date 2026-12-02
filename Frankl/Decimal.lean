import Frankl.IntervalFunctions

namespace Frankl
open Numerics Box Real Set

private def logRange (a b : ℚ) : Box := endpoints (fastLog a 6).lo (fastLog b 6).hi

private theorem logRange_sound {a b : ℚ} {x : ℝ} (ha : 0<a) (hx : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ)) :
    (logRange a b).Holds (log x) := by
  have hb : 0<b := ha.trans_le (Rat.cast_le.mp (hx.1.trans hx.2))
  apply holds_endpoints
  exact ⟨(mem_fastLog ha 6).1.trans (log_le_log (by exact_mod_cast ha) hx.1),
    (log_le_log (lt_of_lt_of_le (by exact_mod_cast ha) hx.1) hx.2).trans (mem_fastLog hb 6).2⟩

private def leftRoot : ℚ := 69090773872540775454/10^20
private def rightRoot : ℚ := 69090773872540775458/10^20
private def equationBox (u : ℚ) := ((point (1-u)).times (logRange (1-u) (1-u))).plus
  ((point u).times (logRange (1+u) (1+u)))

private theorem equationBox_sound {u : ℚ} (hu : u ∈ Ioo (0:ℚ) 1) :
    (equationBox u).Holds (contactEquation u) := by
  have h₁ := logRange_sound (sub_pos.mpr hu.2) ⟨le_refl ((1-u:ℚ):ℝ),le_refl _⟩
  have h₂ := logRange_sound (a:=1+u) (by linarith [hu.1]) ⟨le_refl ((1+u:ℚ):ℝ),le_refl _⟩
  simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,contactEquation,equationBox] using
    ((holds_point (1-u)).times h₁).plus ((holds_point u).times h₂)

private theorem precise_contact : (leftRoot:ℝ) ≤ contactRoot ∧ contactRoot ≤ (rightRoot:ℝ) := by
  have hl : (leftRoot:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num [leftRoot]
  have hr : (rightRoot:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num [rightRoot]
  have el := of_nonneg_check
    ((holds_point 0).minus (equationBox_sound (u:=leftRoot) (by norm_num [leftRoot])))
    (by decide +kernel)
  have er := of_nonneg_check (equationBox_sound (u:=rightRoot) (by norm_num [rightRoot]))
    (by decide +kernel)
  have h := intermediate_value_Icc (show (leftRoot:ℝ) ≤ rightRoot by norm_num [leftRoot,rightRoot])
    (contact_continuous.mono (Icc_subset_Icc hl.1.le hr.2.le))
    (show (0:ℝ) ∈ Icc (contactEquation leftRoot) (contactEquation rightRoot) by
      exact ⟨by simpa using el,er⟩)
  obtain ⟨r,hm,he⟩ := h
  have hR := contactRoot_mem
  norm_num [contactLo,contactHi] at hR
  have := contact_root_unique (x:=r) (y:=contactRoot) ⟨hl.1.trans_le hm.1,hm.2.trans_lt hr.2⟩
    ⟨by linarith [hR.1],by linarith [hR.2]⟩ he contactRoot_eq_zero
  exact this ▸ hm

private def thresholdBox := (point (1/2+1636/10^6)).minus
  ((((point 1).minus (endpoints leftRoot rightRoot)).times (logRange (1+leftRoot) (1+rightRoot))).times
     (((point 2).times (logRange 2 2)).inverse))

/-- All eighteen decimal places quoted for the strict threshold in Theorem 1. -/
theorem cStar_threshold_digits :
    384521259966797796/10^18 < cStar+1636/10^6 ∧ cStar+1636/10^6 < 384521259966797797/10^18 := by
  have h₁ := logRange_sound (a:=1+leftRoot) (b:=1+rightRoot) (x:=1+contactRoot)
    (by norm_num [leftRoot]) (by push_cast;constructor <;> linarith [precise_contact.1,precise_contact.2])
  have h₂ := logRange_sound (a:=2) (b:=2) (x:=2) (by norm_num) (by norm_num)
  have H : thresholdBox.Holds (cStar+1636/10^6) := by
    have h := (holds_point (1/2+1636/10^6)).minus
      ((((holds_point 1).minus (holds_endpoints precise_contact)).times h₁).times
        (((holds_point 2).times h₂).inverse))
    push_cast at h
    convert h using 1 <;> first | rfl | (unfold cStar; ring)
  have hl := of_nonneg_check (H.minus (holds_point (3845212599667977961/10^19))) (by decide +kernel)
  have hu := of_nonneg_check ((holds_point (3845212599667977969/10^19)).minus H) (by decide +kernel)
  push_cast at hl hu
  constructor <;> linarith

end Frankl
