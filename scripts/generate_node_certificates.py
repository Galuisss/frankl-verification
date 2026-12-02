"""Generate exact Lean proofs for the manuscript's 59 response nodes."""
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]
ROWS=json.loads((ROOT/'certificates/inputs.json').read_text())['response']
OUT=ROOT/'Frankl/CertificateNodes'
OUT.mkdir(exist_ok=True)

def rat(q):
    q=Fraction(q)
    return f'({q.numerator}/{q.denominator} : ℚ)'

def exponent(q):
    e=0
    while q*2**e<1:e+=1
    assert q*2**e<=2 and e<=10
    return e

def upper_log(q):
    with localcontext() as c:
        c.prec=75
        v=(Decimal(q.numerator)/Decimal(q.denominator)).ln()
        return Fraction(int((v*10**12).to_integral_value(rounding=ROUND_CEILING))+3,10**12)

s='''import Frankl.CertificateLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! The response and amplitude nodes printed in the manuscript. -/
namespace Frankl.Certificate

def nodeData : List (ℕ × ℕ × ℕ) :=
  ['''+',\n   '.join(f'({a}, {f}, {t})' for a,f,t in ROWS)+''']

noncomputable def nodeX (i : ℕ) : ℝ := (nodeData[i]!.1 : ℝ) / 200
noncomputable def nodeF (i : ℕ) : ℝ := (nodeData[i]!.2.1 : ℝ) / 10^7
noncomputable def nodeT (i : ℕ) : ℝ := (nodeData[i]!.2.2 : ℝ) / 10^7

theorem nodeData_length : nodeData.length = 59 := by decide

theorem node_admissible (i : ℕ) (hi : i < 59) :
    0 ≤ nodeF i ∧ nodeF i ≤ nodeX i ∧ nodeF i ≤ 1-nodeX i := by
  interval_cases i <;> norm_num [nodeX, nodeF, nodeData]

end Frankl.Certificate
'''
(ROOT/'Frankl/CertificateNodeData.lean').write_text(s)
for i,(a,f,t) in enumerate(ROWS):
    dependency = 'Frankl.CertificateNodeData' if i < 2 else f'Frankl.CertificateNodes.Row{i-2:02d}'
    s='''import '''+dependency+'''

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

'''
    for j,(b,g,u) in enumerate(ROWS[:i+1]):
        p=Fraction(a*b,40000)+Fraction(f*g,10**14)
        amp=Fraction(t*u,10**14)
        stmt=f'''theorem pair_{i:02d}_{j:02d} :
    Real.log 2 * nodeT {i} * nodeT {j} ≤
      Real.binEntropy (nodeX {i} * nodeX {j} + nodeF {i} * nodeF {j}) := by
'''
        if amp==0:
            s+=stmt+'  norm_num [nodeT, nodeX, nodeF, nodeData]\n'
            # norm_num establishes nonneg entropy only after exact constants, use theorem.
            s=s.rsplit('  norm_num [nodeT, nodeX, nodeF, nodeData]\n',1)[0]+'''  have h : 0 ≤ nodeX '''+str(i)+' * nodeX '+str(j)+' + nodeF '+str(i)+' * nodeF '+str(j)+''' := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX '''+str(i)+' * nodeX '+str(j)+' + nodeF '+str(i)+' * nodeF '+str(j)+''' ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

'''
            continue
        lp,lq=upper_log(p),upper_log(1-p)
        e,d=exponent(p),exponent(1-p)
        s+=stmt+f'''  have hp : Real.log ({rat(p)} : ℝ) ≤ ({rat(lp)} : ℝ) := by
    apply log_le_of_approx (e := {e})
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ({rat(1-p)} : ℝ) ≤ ({rat(lq)} : ℝ) := by
    apply log_le_of_approx (e := {d})
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := {rat(p)}) (a := {rat(lp)})
      (b := {rat(lq)}) (t := {rat(amp)})
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

'''
    s+=f'''theorem row_{i:02d} (j : ℕ) (hj : j ≤ {i}) :
    Real.log 2 * nodeT {i} * nodeT j ≤
      Real.binEntropy (nodeX {i} * nodeX j + nodeF {i} * nodeF j) := by
  interval_cases j
'''
    s+=''.join(f'  · exact pair_{i:02d}_{j:02d}\n' for j in range(i+1))
    s+='\nend Frankl.Certificate\n'
    (OUT/f'Row{i:02d}.lean').write_text(s)
s=''.join(f'import Frankl.CertificateNodes.Row{i:02d}\n' for i in range(len(ROWS)))
s+='''
namespace Frankl.Certificate

/-- Every unordered pair of the manuscript's response nodes satisfies the entropy minorant. -/
theorem node_entropy (i j : ℕ) (hi : i < 59) (hj : j < 59) :
    Real.log 2 * nodeT i * nodeT j ≤
      Real.binEntropy (nodeX i * nodeX j + nodeF i * nodeF j) := by
  wlog h : j ≤ i generalizing i j
  · have hh := this j i hj hi (by omega)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  interval_cases i
'''
s+=''.join(f'  · exact row_{i:02d} j h\n' for i in range(len(ROWS)))
s+='\nend Frankl.Certificate\n'
(ROOT/'Frankl/CertificateNodes.lean').write_text(s)
print(f'Generated {len(ROWS)} nodes and {len(ROWS)*(len(ROWS)+1)//2} pair proofs')
