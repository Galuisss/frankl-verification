import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace Frankl.Certificate

private inductive BitWiring where
  | zero | input | mask (bits : ℕ) (x : BitWiring)
  | bor (x y : BitWiring) | left (x : BitWiring) (w : ℕ) | right (x : BitWiring) (w : ℕ)

private def BitWiring.eval : BitWiring → ℕ → ℕ
  | .zero,_ => 0
  | .input,x => x
  | .mask m e,x => e.eval x &&& m
  | .bor e f,x => e.eval x ||| f.eval x
  | .left e w,x => e.eval x <<< w
  | .right e w,x => e.eval x >>> w

private def BitWiring.sources : BitWiring → ℕ → List ℕ
  | .zero,_ => []
  | .input,i => [i]
  | .mask m e,i => if m.testBit i then e.sources i else []
  | .bor e f,i => e.sources i ++ f.sources i
  | .left e w,i => if w≤i then e.sources (i-w) else []
  | .right e w,i => e.sources (w+i)

private theorem BitWiring.testBit_eval (e : BitWiring) (x i : ℕ) :
    (e.eval x).testBit i = (e.sources i).any x.testBit := by
  induction e generalizing i with
  | zero => simp [eval,sources]
  | input => simp [eval,sources]
  | mask m e ih =>
    by_cases h : m.testBit i <;> simp [eval,sources,ih,h]
  | bor e f ih jh => simp [eval,sources,ih,jh]
  | left e w ih => by_cases h : w≤i <;> simp [eval,sources,ih,h]
  | right e w ih => simp [eval,sources,ih]

private def basicWire : ℕ → BitWiring
  | 0 => .zero
  | k+1 => .bor (.left (.mask 4294967295 (.right .input (32*k))) (128*k)) (basicWire k)

def extractLane32 (x i : ℕ) : ℕ := (x >>> (32*i)) &&& 4294967295

theorem extractLane32_lt (x i : ℕ) : extractLane32 x i < 2^32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem basicWire_spec (n x : ℕ) :
    (basicWire n).eval x = ∑ i ∈ Finset.range n, extractLane32 x i * (2^128)^i ∧
    (basicWire n).eval x < 2^(128*n) := by
  induction n with
  | zero => simp [basicWire,BitWiring.eval]
  | succ n ih =>
    change ((extractLane32 x n <<< (128*n)) ||| (basicWire n).eval x) = _ ∧
      ((extractLane32 x n <<< (128*n)) ||| (basicWire n).eval x) < _
    rw [← Nat.shiftLeft_add_eq_or_of_lt ih.2, Nat.shiftLeft_eq]
    have hp : (2^128:ℕ)^n = 2^(128*n) := (pow_mul ..).symm
    refine ⟨?_,?_⟩
    · rw [Finset.sum_range_succ,hp,ih.1,Nat.add_comm]
    · have hmax : extractLane32 x n + 1 ≤ 2^128 := by
        have h := extractLane32_lt x n
        omega
      change extractLane32 x n*2^(128*n)+(basicWire n).eval x < 2^(128*(n+1))
      calc _ < extractLane32 x n*2^(128*n)+2^(128*n) := Nat.add_lt_add_left ih.2 _
           _ = (extractLane32 x n+1)*2^(128*n) := by ring
           _ ≤ 2^128*2^(128*n) := Nat.mul_le_mul_right _ hmax
           _ = _ := by rw [←pow_add];congr 1;omega

private def fastWire : BitWiring :=
  let w0 := BitWiring.mask ((1 <<< 352)-1) .input
  let w8 := BitWiring.mask 14242792383964888162918480513252695902923140049630079210892135138683315717584488350366451127883718379824573037522384996652314670654102996049563006901441722293865669724660707717900074428453856368519701557159642773933838038468743858370806066637665226531009860155719263949691342047710997982203185052247743030588341583758749230312554858807295 (.bor w0 (.left w0 768))
  let w4 := BitWiring.mask 14242792383964888162918480513252695902923140049630079210892135138683315717584488350366451127883718379824573037522384996652314670654102996049563011463882339916060888365832313418191399308274555687137035036778135675003159119666764543691224006285503561451555403676463805747284449060821997559823958680122950726530413506501135157352616737898495 (.bor w8 (.left w8 384))
  let w2 := BitWiring.mask 89403456769322335115393865682087681891870021879717400562529859166831469491109168702598951338345937546039398126700161909401062873826057448749290790632701172725687217369204471601824942632764875555006116617759973006061106187037532227076330660313910569293201767771940301460294108857534940339290944426157730159781691458564916991812231685244018611573052879442135430981620716076907674747011549412458495 (.bor w4 (.left w4 192))
  let w1 := BitWiring.mask 89403456769322335115393865682087681892132755025658208072348831215032705342613696855991401543703202892748844925822589446034438232332650539603075842130872025975589092148826562163940119281405758622648099964821510267226957051157521155501493745164647743657161133286006776170392049934395517146330094835979707730330293286905696214613794280925501622899049629435187276206950973059187695897076575812714495 (.bor w2 (.left w2 96))
  w1

/-- Spread eleven adjacent 32-bit entries into 128-bit digits. -/
def expandLanes (x : ℕ) : ℕ :=
  let w0 := x &&& ((1 <<< 352)-1)
  let w8 := (w0 ||| (w0 <<< 768)) &&& 14242792383964888162918480513252695902923140049630079210892135138683315717584488350366451127883718379824573037522384996652314670654102996049563006901441722293865669724660707717900074428453856368519701557159642773933838038468743858370806066637665226531009860155719263949691342047710997982203185052247743030588341583758749230312554858807295
  let w4 := (w8 ||| (w8 <<< 384)) &&& 14242792383964888162918480513252695902923140049630079210892135138683315717584488350366451127883718379824573037522384996652314670654102996049563011463882339916060888365832313418191399308274555687137035036778135675003159119666764543691224006285503561451555403676463805747284449060821997559823958680122950726530413506501135157352616737898495
  let w2 := (w4 ||| (w4 <<< 192)) &&& 89403456769322335115393865682087681891870021879717400562529859166831469491109168702598951338345937546039398126700161909401062873826057448749290790632701172725687217369204471601824942632764875555006116617759973006061106187037532227076330660313910569293201767771940301460294108857534940339290944426157730159781691458564916991812231685244018611573052879442135430981620716076907674747011549412458495
  let w1 := (w2 ||| (w2 <<< 96)) &&& 89403456769322335115393865682087681892132755025658208072348831215032705342613696855991401543703202892748844925822589446034438232332650539603075842130872025975589092148826562163940119281405758622648099964821510267226957051157521155501493745164647743657161133286006776170392049934395517146330094835979707730330293286905696214613794280925501622899049629435187276206950973059187695897076575812714495
  w1

theorem expandLanes_eq (x : ℕ) :
    expandLanes x = ∑ i : Fin 11, extractLane32 x i * (2^128)^i.val := by
  have hw : ∀ i : Fin 1408, fastWire.sources i = (basicWire 11).sources i := by
    set_option maxHeartbeats 0 in
    set_option maxRecDepth 10000 in
    decide +kernel
  have he : fastWire.eval x = (basicWire 11).eval x := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 1408
    · simp only [BitWiring.testBit_eval,hw ⟨i,hi⟩]
    · have hpow : (2:ℕ)^1408 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hfast : fastWire.eval x < 2^1408 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      rw [Nat.testBit_lt_two_pow (hfast.trans_le hpow),
        Nat.testBit_lt_two_pow ((basicWire_spec 11 x).2.trans_le hpow)]
  calc expandLanes x = fastWire.eval x := rfl
       _ = _ := he.trans (basicWire_spec 11 x).1 |>.trans (Fin.sum_univ_eq_sum_range ..).symm

end Frankl.Certificate
