import Mathlib

/-!
# The nonsplit elliptic curve J and its quadratic twists

D=-1 gives the original model. A positive D gives the twist by -D.
-/
namespace AstraJ
open WeierstrassCurve
variable {k : Type*} [Field k]

def J (m D : k) : WeierstrassCurve.Affine k :=
  ⟨0,-2*D*(1+m),0,D^2*(1-m)^2,0⟩

abbrev Points (m D : k) := (J m D).Point

theorem original (m : k) :
    J m (-1) = (⟨0,2*(1+m),0,(1-m)^2,0⟩ : WeierstrassCurve.Affine k) := by
  ext <;> simp [J]

theorem equation {m D x y : k} :
    (J m D).Equation x y ↔ y^2=x*(x^2-2*D*(1+m)*x+D^2*(1-m)^2) := by
  rw [Affine.equation_iff]
  change y^2 + 0*x*y + 0*y = x^3 + -2*D*(1+m)*x^2 + D^2*(1-m)^2*x + 0 ↔ _
  ring_nf

theorem neg_y {m D : k} (x y : k) : (J m D).negY x y= -y := by
  simp [Affine.negY,J]

end AstraJ
#print axioms AstraJ.original
#print axioms AstraJ.equation
