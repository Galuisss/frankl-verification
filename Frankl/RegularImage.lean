import Frankl.Family

/-! Quantitative control of the uniform law on a finite image. -/

noncomputable section

namespace Frankl

private theorem image_error_aux {N M a m : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hMN : M ≤ N) (hm : 0 ≤ m) (hmM : m ≤ M) (hma : m ≤ a)
    (hcomp : M - m ≤ N - a) :
    |a / N - m / M| ≤ (N - M) / N := by
  rw [div_sub_div _ _ hN.ne' hM.ne', abs_div, abs_of_pos (mul_pos hN hM)]
  apply (div_le_div_iff₀ (mul_pos hN hM) hN).2
  have hD : 0 ≤ N - M := sub_nonneg.mpr hMN
  have hupper : a * M - m * N ≤ (N - M) * M := by
    have h1 : a * M ≤ (N - M + m) * M := mul_le_mul_of_nonneg_right (by linarith) hM.le
    have h2 : m * M ≤ m * N := mul_le_mul_of_nonneg_left hMN hm
    nlinarith
  have hlower : -((N - M) * M) ≤ a * M - m * N := by
    have h1 : m * M ≤ a * M := mul_le_mul_of_nonneg_right hma hM.le
    have h2 : m * (N - M) ≤ M * (N - M) := mul_le_mul_of_nonneg_right hmM hD
    nlinarith
  have h := abs_le.mpr ⟨hlower, hupper⟩
  calc
    |a * M - N * m| * N = |a * M - m * N| * N := by rw [mul_comm N m]
    _ ≤ ((N - M) * M) * N := mul_le_mul_of_nonneg_right h hN.le
    _ = (N - M) * (N * M) := by ring

/-- For any event, the discrepancy between the push-forward of a uniform input and
    the uniform law on its image is at most the fraction of rows lost. -/
theorem uniform_image_error {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → κ) (p : κ → Prop) [DecidablePred p] :
    |((S.filter fun x => p (f x)).card : ℝ) / S.card -
        (((S.image f).filter p).card : ℝ) / (S.image f).card| ≤
      ((S.card : ℝ) - (S.image f).card) / S.card := by
  have himage : ((S.image f).filter p).card ≤ (S.filter fun x => p (f x)).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_le
  have himage_neg : ((S.image f).filter fun y => ¬ p y).card ≤
      (S.filter fun x => ¬ p (f x)).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_le
  have hpartition := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x => p (f x))
  have hpartition_image := Finset.card_filter_add_card_filter_not (s := S.image f) (p := p)
  apply image_error_aux
  · exact_mod_cast hS.card_pos
  · exact_mod_cast (hS.image f).card_pos
  · exact_mod_cast Finset.card_image_le (s := S) (f := f)
  · positivity
  · exact_mod_cast Finset.card_filter_le (s := S.image f) (p := p)
  · exact_mod_cast himage
  · have h1 : (((S.image f).filter p).card : ℝ) +
        ((S.image f).filter fun y => ¬ p y).card = (S.image f).card := by
      exact_mod_cast hpartition_image
    have h2 : ((S.filter fun x => p (f x)).card : ℝ) +
        (S.filter fun x => ¬ p (f x)).card = S.card := by
      exact_mod_cast hpartition
    have h3 : (((S.image f).filter fun y => ¬ p y).card : ℝ) ≤
        (S.filter fun x => ¬ p (f x)).card := by exact_mod_cast himage_neg
    linarith


/-- A decoder identifies a subset on which the encoding is injective. -/
theorem injective_on_decodable {ι κ : Type*} (f : ι → κ) (decode : κ → ι) :
    Set.InjOn f {x | decode (f x) = x} := by
  intro x hx y hy h
  exact hx.symm.trans ((congrArg decode h).trans hy)

/-- Correctly decodable input rows give a lower bound on the number of distinct images. -/
theorem card_image_ge_decodable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (decode : κ → ι) :
    (S.filter fun x => decode (f x) = x).card ≤ (S.image f).card := by
  have hi : Set.InjOn f ((S.filter fun x => decode (f x) = x) : Set ι) := by
    intro x hx y hy h
    exact injective_on_decodable f decode (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 h
  calc
    _ = ((S.filter fun x => decode (f x) = x).image f).card :=
      (Finset.card_image_of_injOn hi).symm
    _ ≤ (S.image f).card := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

/-- Any upper bound on the decoding failure fraction also bounds the uniform-image error. -/
theorem uniform_image_error_of_decode {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → κ) (decode : κ → ι)
    (p : κ → Prop) [DecidablePred p] (ε : ℝ)
    (hε : ((S.filter fun x => decode (f x) ≠ x).card : ℝ) / S.card ≤ ε) :
    |((S.filter fun x => p (f x)).card : ℝ) / S.card -
        (((S.image f).filter p).card : ℝ) / (S.image f).card| ≤ ε := by
  apply (uniform_image_error S hS f p).trans
  have hcard := card_image_ge_decodable S f decode
  have hpartition := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x => decode (f x) = x)
  have hle : (S.card : ℝ) - (S.image f).card ≤
      (S.filter fun x => decode (f x) ≠ x).card := by
    have h1 : ((S.filter fun x => decode (f x) = x).card : ℝ) ≤ (S.image f).card := by
      exact_mod_cast hcard
    have h2 : ((S.filter fun x => decode (f x) = x).card : ℝ) +
        (S.filter fun x => decode (f x) ≠ x).card = S.card := by
      exact_mod_cast hpartition
    linarith

  exact (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)).trans hε

end Frankl
