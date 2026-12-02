import Frankl.MomentCells.Part31

namespace Frankl
open Numerics

theorem entropy_le_phi {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.binEntropy x ≤ (4/5)*phi x + 27/400 := by
  have h : MomentRange 0 0 :=
    (moment_range_join (moment_range_join (moment_range_join (moment_range_join moment_4_0
  (moment_range_join moment_5_2
  (moment_range_join moment_6_6
  (moment_range_join moment_7_14
  moment_7_15))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join moment_8_32
  moment_8_33)
  (moment_range_join (moment_range_join moment_9_68
  moment_9_69)
  (moment_range_join moment_9_70
  moment_9_71)))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join moment_10_144
  moment_10_145)
  (moment_range_join moment_10_146
  moment_10_147))
  (moment_range_join (moment_range_join moment_10_148
  moment_10_149)
  (moment_range_join moment_10_150
  moment_10_151)))
  (moment_range_join (moment_range_join (moment_range_join moment_10_152
  moment_10_153)
  (moment_range_join moment_10_154
  moment_10_155))
  (moment_range_join moment_9_78
  moment_9_79))))
  (moment_range_join (moment_range_join (moment_range_join moment_8_40
  moment_8_41)
  moment_7_21)
  moment_6_11))
  moment_4_3))
  moment_2_1)
  moment_1_1)
  exact h x (by simpa using hx.1) (by simpa using hx.2)

end Frankl
