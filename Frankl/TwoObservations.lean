import Frankl.Moments

namespace Frankl
open FiniteLaw

/-- Quadratic interpolation correction for the early observation. -/
def earlyValue (v a b F G k l : ℝ) : ℝ :=
  (1-v)*F + v*G + v*(1-v)*(b-a)*(k-l)

/-- The pointwise comparison on one interpolation segment. -/
theorem interpolate_potentials {x h m a b F G k l N v : ℝ}
    (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ha : F + k*(x-a) + N ≤ (a-m)*h)
    (hb : G + l*(x-b) + N ≤ (b-m)*h) :
    earlyValue v a b F G k l + N + ((1-v)*k+v*l)*(x-((1-v)*a+v*b))
      ≤ ((1-v)*a+v*b-m)*h := by
  unfold earlyValue
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left hb hv.1]

/-- Each early observation chooses its adjacent pair of nodes. The late potential
can be the minimum of the affine bounds over the whole table. -/
theorem two_observations {α β ι : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (Y : α → β) (X h N : α → ℝ) (m : ℝ)
    (a F k : ι → ℝ) (left right : β → ι) (v : β → ℝ)
    (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ y, (p.conditionOr Y y).mean X = (1-v y)*a (left y) + v y*a (right y))
    (hN : ∀ j i, F j + k j*(X i-a j) + N i ≤ (a j-m)*h i) :
    (p.map Y).mean (fun y => earlyValue (v y) (a (left y)) (a (right y))
      (F (left y)) (F (right y)) (k (left y)) (k (right y))) + p.mean N ≤
      p.mean (fun i => ((p.conditionOr Y (Y i)).mean X-m) * h i) := by
  let row := p.conditionOr Y
  let early := fun y => earlyValue (v y) (a (left y)) (a (right y))
    (F (left y)) (F (right y)) (k (left y)) (k (right y))
  have H (y) : early y + (row y).mean N ≤ ((row y).mean X - m) * (row y).mean h := by
    let s := (row y).mean X
    let t := (1-v y)*k (left y) + v y*k (right y)
    have hh (i) : early y + N i + t*(X i-s) ≤ (s-m)*h i := by
      dsimp [s, row]
      rw [ha]
      exact interpolate_potentials (hv y) (hN (left y) i) (hN (right y) i)
    have hh' := (row y).mean_mono hh
    simpa [s] using hh'
  have H' := (p.map Y).mean_mono H
  dsimp only [row, early] at H'
  simpa only [mean_add, mean_condition, mean_cond_mul] using H'

end Frankl
