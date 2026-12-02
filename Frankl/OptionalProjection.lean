import Frankl.PartitionTheorem
import Frankl.EntropyWeighted
import Frankl.BudgetFibre
import Frankl.MainAnalytic

namespace Frankl
open Finset Real FiniteLaw
noncomputable section

theorem entropy_minus_cost {α : Type*} [DecidableEq α] {F : Family α}
    (hF : UnionClosed F) (hn : F.Nonempty) (p : FiniteLaw {A // A∈F}) {k : ℝ} (hk : 0<k) :
    p.entropy-k*p.mean (fun A => (A.1.card:ℝ)) ≤ (log (1+exp (-k))/log 2)*log F.card := by
  let w := fun A : {A // A∈F} => exp (-k*(A.1.card:ℝ))
  let Z := ∑ A, w A
  have hw (A) : 0 < w A := exp_pos _
  have hZ : 0 < Z := by
    obtain ⟨a,ha⟩ := hn
    exact (hw ⟨a,ha⟩).trans_le (single_le_sum (fun j _ => (hw j).le) (mem_univ _))
  let q : FiniteLaw {A // A∈F} :=
    ⟨fun A => w A/Z, fun A => div_nonneg (hw A).le hZ.le,by rw [←sum_div,show ∑ A,w A=Z from rfl,div_self hZ.ne']⟩
  have H := p.entropy_le_crossEntropy q (fun A _ => (div_pos (hw A) hZ).ne')
  have hq (A : {A // A∈F}) : -log (q.mass A) = k*A.1.card+log Z := by
    change -log (exp (-k*(A.1.card:ℝ))/Z) = _
    rw [log_div (exp_pos _).ne' hZ.ne',log_exp]
    ring
  simp_rw [hq] at H
  rw [mean_add,mean_smul,mean_const] at H
  have he : Z = generatingSum F (exp (-k)) := by
    change (∑ A : {A // A∈F}, (fun C : Finset α => exp (-k*C.card)) A.1) = ∑ C ∈ F, exp (-k)^C.card
    rw [Finset.sum_coe_sort F (fun C : Finset α => exp (-k*C.card))]
    apply sum_congr rfl
    intro A _
    rw [← exp_nat_mul]
    congr 1
    ring
  have Hgen := hF.generatingSum_le hn (exp_pos (-k)).le (exp_le_one_iff.mpr (by linarith))
  rw [←he] at Hgen
  have Hp := log_le_log hZ Hgen
  rw [log_rpow (by positivity)] at Hp
  calc p.entropy-k*p.mean (fun A => (A.1.card:ℝ)) ≤ log Z := by linarith only [H]
       _ ≤ _ := Hp.trans_eq (by ring)

def projection {α : Type*} [DecidableEq α] (F : Family α) (S : Finset α) := F.image (fun A => A∩S)

theorem UnionClosed.projection {α : Type*} [DecidableEq α] {F : Family α} (hF : UnionClosed F) (S : Finset α) :
    UnionClosed (projection F S) := by
  intro A hA B hB
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hB
  exact mem_image.mpr ⟨C∪D,hF hC hD,union_inter_distrib_right ..⟩

/-- The projected trace minus its expected-size price is bounded by the
partition function of a projected fibre; the choice of S is arbitrary. -/
theorem projected_entropy_budget {α : Type*} [DecidableEq α] {F : Family α}
    (hF : UnionClosed F) (hn : F.Nonempty) (p : FiniteLaw {A // A∈F}) (S : Finset α) {k : ℝ} (hk : 0<k) :
    let q := p.map (fun A => (⟨A.1∩S,mem_image_of_mem _ A.2⟩ : {C // C∈projection F S}))
    q.entropy-k*q.mean (fun A => (A.1.card:ℝ)) ≤ (log (1+exp (-k))/log 2)*log F.card := by
  let hP := hn.image (fun A => A∩S)
  intro q
  have H := entropy_minus_cost (hF.projection S) hP q hk
  apply H.trans
  have hcard : ((projection F S).card:ℝ) ≤ F.card := by exact_mod_cast Finset.card_image_le
  have hpos : 0 < ((projection F S).card:ℝ) := by exact_mod_cast hP.card_pos
  have hlog : 0 ≤ log (1+exp (-k)) := log_nonneg (by linarith [exp_pos (-k)])
  exact mul_le_mul_of_nonneg_left (log_le_log hpos hcard) (div_nonneg hlog (log_pos (by norm_num)).le)

def presenceBits {n : ℕ} (A : Finset (Fin n)) (j : ℕ) : Bool :=
  if hj : j<n then decide (⟨j,hj⟩ ∈ A) else false

theorem restricted_positive_part_budget {n : ℕ} {F : Family (Fin n)} (hF : UnionClosed F)
    (hn : F.Nonempty) (p : FiniteLaw {A // A∈F}) {k : ℝ} (hk : 0<k) :
    let bits := fun (A : {A // A∈F}) => presenceBits A.1
    ∑ i : Fin n, max (p.localEntropy bits i-k*p.mean (fun A => if i ∈ A.1 then 1 else 0)) 0 ≤
      (log (1+exp (-k))/log 2)*log F.card := by
  classical
  intro bits
  let e := fun i : Fin n => p.localEntropy bits i
  let freq := fun i : Fin n => p.mean fun A => if i∈A.1 then 1 else 0
  let S := univ.filter (fun i : Fin n => k*freq i < e i)
  let trace := fun A : {A // A∈F} => (⟨A.1∩S,mem_image_of_mem _ A.2⟩ : {C // C∈projection F S})
  let q := p.map trace
  let masked := fun (A : {A // A∈F}) => presenceBits (trace A).1
  let decode := fun (j : ℕ) (v : BitWord j) (i : Fin j) =>
    if hi : i.val<n then (v i && decide ((⟨i.val,hi⟩ : Fin n) ∈ S)) else false
  have H := p.sum_conditionalEntropyOf_le masked n (bitPrefix bits) decode (by
    intro j A; funext i
    dsimp [masked,decode,trace,bits,bitPrefix,presenceBits]
    split_ifs <;> simp_all)
  have hmap := q.entropy_map_le (fun A : {C // C ∈ projection F S} => bitPrefix (fun C => presenceBits C.1) n A)
  have hcomp : (q.map (bitPrefix (fun C : {C // C∈projection F S} => presenceBits C.1) n)) =
      p.map (bitPrefix masked n) := by rw [show q=p.map trace by rfl,FiniteLaw.map_map];rfl
  rw [hcomp] at hmap
  have Hsum : ∑ i ∈ S, e i ≤ q.entropy := by
    apply le_trans _ (H.trans hmap)
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i ∈ S, p.conditionalEntropyOf (fun A => masked A i) (bitPrefix bits i) := by
        apply sum_congr rfl
        intro i hi
        have heq : (fun A => masked A i) = (fun A => bits A i) := by
          funext A
          simp [masked,trace,bits,presenceBits,i.isLt,hi]
        rw [heq]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        p.conditionalEntropyOf_nonneg _ _)
  have Hcard : q.mean (fun A => (A.1.card:ℝ)) = ∑ i ∈ S, freq i := by
    rw [show q=p.map trace by rfl,mean_map_comp]
    simp only [freq, mean, Function.comp_apply]
    rw [sum_comm (s:=S)]
    apply sum_congr rfl
    intro A _
    rw [← mul_sum]
    congr 1
    change ((A.1∩S).card:ℝ) = ∑ i ∈ S, if i ∈ A.1 then (1:ℝ) else 0
    rw [← sum_filter]
    have heq : S.filter (fun i => i∈A.1) = A.1∩S := by ext; simp [and_comm]
    simp [heq]
  have G := projected_entropy_budget hF hn p S hk
  change q.entropy-k*q.mean (fun A => (A.1.card:ℝ)) ≤ _ at G
  rw [Hcard] at G
  calc
    (∑ i, max (e i-k*freq i) 0) = ∑ i ∈ S, (e i-k*freq i) := by
      rw [show S=univ.filter (fun i : Fin n => k*freq i<e i) by rfl,sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs with hi
      · exact max_eq_left (sub_nonneg.mpr hi.le)
      · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
    _ ≤ _ := by rw [sum_sub_distrib,←mul_sum];linarith

end
end Frankl
