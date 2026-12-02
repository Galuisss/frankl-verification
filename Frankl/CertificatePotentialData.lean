import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

namespace Frankl.Certificate

/-- Potential nodes `(200 a, 10⁷ F, 10⁷ k)` from the manuscript. -/
def potentialData : List (ℕ × ℤ × ℤ) :=
  [(0, 0, -17872383),
   (10, -987019, -9590447),
   (20, -1448322, -7270628),
   (30, -1671134, -5551858),
   (40, -1735024, -4263243),
   (50, -1668816, -3707055),
   (60, -1548737, -3180312),
   (70, -1384960, -2833111),
   (80, -1184028, -2071423),
   (90, -1002470, -2227711),
   (100, -726519, -833574),
   (110, -420185, -763973),
   (112, -375193, -669987),
   (114, -310152, -495612),
   (116, -250681, -432209),
   (118, -191067, -323842),
   (120, -129285, -215475),
   (122, -65335, -107107),
   (124, -1690, -2726),
   (126, 60253, 95639),
   (128, 122578, 191529),
   (130, 185095, 284761),
   (132, 248407, 376374),
   (134, 312494, 466409),
   (136, 377827, 555628),
   (138, 443915, 643356),
   (139, 477131, 686520),
   (140, 499488, 713554),
   (142, 522955, 736556),
   (144, 584824, 881615),
   (145, 614850, 848069),
   (146, 637242, 872934),
   (150, 664668, 886224),
   (155, 739907, 954718),
   (160, 834684, 1043354),
   (170, 913088, 1074221),
   (180, 868680, 965200),
   (190, 1079156, 1135954),
   (200, 0, 2103850)]

def potentialCoordinate (i : ℕ) : ℕ := potentialData[i]!.1
noncomputable def potentialX (i : ℕ) : ℝ := (potentialCoordinate i : ℝ)/200
noncomputable def potentialF (i : ℕ) : ℝ := (potentialData[i]!.2.1 : ℝ)/10^7
noncomputable def potentialK (i : ℕ) : ℝ := (potentialData[i]!.2.2 : ℝ)/10^7

theorem potentialData_length : potentialData.length = 39 := by decide

theorem potentialCoordinates_strictMono :
    StrictMono (fun i : Fin 39 => potentialCoordinate i.val) := by
  unfold StrictMono
  decide +kernel

theorem potentialX_strictMono : StrictMono (fun i : Fin 39 => potentialX i.val) := by
  intro i j hij
  have h := potentialCoordinates_strictMono hij
  have h' : (potentialCoordinate i.val : ℝ) < potentialCoordinate j.val := by exact_mod_cast h
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 200)).2 h'

theorem potential_endpoints : potentialX 0 = 0 ∧ potentialX 38 = 1 := by
  norm_num [potentialX, potentialCoordinate, potentialData]

end Frankl.Certificate
