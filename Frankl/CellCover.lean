import Frankl.CertificateIntervals

namespace Frankl.Numerics
open Certificate

def Covers (P : ℝ → Prop) (a b : ℚ) : Prop := ∀ x, Encloses a b x → P x

theorem cover_join {P : ℝ → Prop} {a c b : ℚ} (h : Covers P a c) (h' : Covers P c b) :
    Covers P a b := by
  intro x hx
  rcases le_total x (c:ℝ) with hl|hr
  · exact h x ⟨hx.1,hl⟩
  · exact h' x ⟨hr,hx.2⟩

end Frankl.Numerics
