import DotsBTraceTangent

/-! Doubling any divisor coprime to the vertical tangent divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsBTrace
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def newton (m : k) (B u : k[X]) : k[X] := B - u*(B^2 - cubic m)

lemma newton_div {u v : k[X]} (hd : f ∣ B^2-cubic m)
    (hinv : u*(2*B) + v*f = 1) : f^2 ∣ (newton m B u)^2-cubic m := by
  obtain ⟨L,hL⟩ := hd
  refine ⟨v*L + u^2*L^2,?_⟩
  rw [newton,hL]
  linear_combination hL - (f*L)*hinv

lemma newton_unique {u v a b : k[X]} (hd : f ∣ B^2-cubic m)
    (h : u*(2*B) + v*f=1) (h' : a*(2*B)+b*f=1) :
    f^2 ∣ newton m B u - newton m B a := by
  obtain ⟨L,hL⟩ := hd
  refine ⟨(a*v-u*b)*L,?_⟩
  rw [newton,newton,hL]
  linear_combination -(a*f*L)*h + (u*f*L)*h'

theorem lifted {u v : k[X]} (hf : f.Monic) (hg : f.natDegree = r+1)
    (hd : f ∣ B^2-cubic m) (hinv : u*(2*B) + v*f=1)
    (hs : Checks m r (f^2) (newton m B u)) :
    Cert m r (f^2) (newton m B u) := by
  refine ⟨hf.pow 2,?_,newton_div hd hinv,hs⟩
  rw [natDegree_pow,hg]
  omega

end DotsBTrace
#print axioms DotsBTrace.lifted
#print axioms DotsBTrace.newton_unique
