import Mathlib.Tactic
import Mathlib.Data.Rat.Floor

namespace Frankl.Numerics

/-- An unreduced rational carried to the final 80-bit outward rounding. -/
structure LogFraction where
  numerator : ℤ
  denominator : ℕ

namespace LogFraction

def value (f : LogFraction) : ℚ := mkRat f.numerator f.denominator

/-- For the first three odd Taylor terms, both endpoints
use the denominator `15*d^5*(d^2-|n|^2)`. -/
def correction (n : ℤ) (d : ℕ) (upper : Bool) : LogFraction :=
  let gap := d^2-n.natAbs^2
  let mid := 2*(15*n*(d:ℤ)^4+5*n^3*(d:ℤ)^2+3*n^5)*(gap:ℤ)
  let e := (30*n.natAbs^7 : ℕ)
  ⟨if upper then mid+(e:ℤ) else mid-(e:ℤ), 15*d^5*gap⟩

theorem correction_eq (n : ℤ) (d : ℕ) (hu : n.natAbs < d) :
    let u := (n:ℚ)/(d:ℚ)
    let c := 2*(u+u^3/3+u^5/5)
    let e := 2*|u|^7/(1-u^2)
    ((correction n d false).value,(correction n d true).value) = (c-e,c+e) := by
  dsimp only
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have hn : (n.natAbs:ℚ) < d := by exact_mod_cast hu
  have hh : (n.natAbs:ℚ)^2 < (d:ℚ)^2 := by nlinarith [sq_nonneg ((d:ℚ)-(n.natAbs:ℚ)), Nat.cast_nonneg (α:=ℚ) n.natAbs]
  have hgap : n.natAbs^2 ≤ d^2 := by exact_mod_cast hh.le
  have de : (d:ℚ)^2-(n.natAbs:ℚ)^2 ≠ 0 := (sub_pos.mpr hh).ne'
  have hnum : ((n.natAbs:ℕ):ℚ) = |(n:ℚ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have hsq : ((n.natAbs:ℚ))^2=(n:ℚ)^2 := by rw [hnum,sq_abs]
  unfold correction value
  change (mkRat _ _,mkRat _ _) = _
  rw [Rat.mkRat_eq_div,Rat.mkRat_eq_div]
  simp only [Bool.false_eq_true,↓reduceIte]
  push_cast [Nat.cast_sub hgap]
  simp only [abs_div,show |(d:ℚ)|=(d:ℚ) from abs_of_nonneg (Nat.cast_nonneg d),←hnum]
  rw [hsq] at de ⊢
  have hh' : 1-((n:ℚ)/d)^2 ≠ 0 := by
    rw [div_pow,sub_ne_zero,ne_eq,eq_div_iff (pow_ne_zero _ hd)]
    simpa only [one_mul,sub_ne_zero] using de
  congr 1 <;> field_simp <;> ring

def addAnchor (f : LogFraction) (anchor : ℤ) : LogFraction :=
  ⟨anchor*(f.denominator:ℤ)+(10:ℤ)^21*f.numerator,(10:ℕ)^21*f.denominator⟩

theorem addAnchor_value (f : LogFraction) (anchor : ℤ) (hf : f.denominator≠0) :
    (addAnchor f anchor).value = (anchor:ℚ)/10^21 + f.value := by
  simp only [addAnchor,value,Rat.mkRat_eq_div,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hd : (f.denominator:ℚ)≠0 := by exact_mod_cast hf
  field_simp

def round (f : LogFraction) (s : ℚ) (upper : Bool) : ℚ :=
  let n : ℤ := s.num*f.numerator*(2:ℤ)^80
  let d : ℕ := s.den*f.denominator
  let k := if upper then -((-n)/(d:ℤ)) else n/(d:ℤ)
  mkRat k ((2:ℕ)^80)

theorem round_eq (f : LogFraction) (s : ℚ) (upper : Bool) :
    f.round s upper =
      (if upper then (⌈s*f.value*2^80⌉:ℤ) else ⌊s*f.value*2^80⌋)/(2:ℚ)^80 := by
  let n : ℤ := s.num*f.numerator*(2:ℤ)^80
  let d : ℕ := s.den*f.denominator
  have H : s*f.value*2^80 = (n:ℚ)/d := by
    unfold n d value
    rw [Rat.mkRat_eq_div]
    push_cast
    conv_lhs => lhs; lhs; rw [← s.num_div_den]
    ring
  rw [H]
  cases upper <;> simp only [round,Bool.false_eq_true,↓reduceIte,Rat.mkRat_eq_div,Nat.cast_pow,Nat.cast_ofNat,
      Rat.floor_intCast_div_natCast,Rat.ceil_intCast_div_natCast]
  all_goals rfl

end LogFraction
end Frankl.Numerics
