import ReciprocalSums.ModularProjectors.GoodRecord

/-! A homogeneous analytic atlas for the semistable companion. Here
a,b are the coefficients a₂ and a₄ of Y²+XY=X³+aX²+bX. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function
open scoped Classical Topology MatrixGroups

abbrev T := Fin 3 → ℂ

def Same (v w:T) : Prop := ∃ c:ℂ, c≠0 ∧ ∀i:Fin 3, v i=c*w i

def Gamma (F:ℂ→T) (z:ℂ) : Prop := ∀ i:Fin 3, AnalyticAt ℂ (fun t => F t i) z

def Cubic (a b:ℂ) (v:T) : Prop :=
  v 1^2*v 2 + v 0*v 1*v 2 = v 0^3 + a*v 0^2*v 2 + b*v 0*v 2^2

def Local (J:ℍ→T) : Prop :=
  ∀z:ℂ, 0<z.im → ∃F:ℂ→T, Gamma F z ∧ F z≠0 ∧
    ∀ᶠ t in 𝓝 z, Same (J (ofComplex t)) (F t)

def Ends (J:ℍ→T) : Prop :=
  ∀γ:SL(2,ℤ), ∃ (F:ℂ→T) (h:ℕ), 0<h ∧ Gamma F 0 ∧ F 0≠0 ∧
    ∀ᶠ z:ℍ in atImInfty, Same (J (γ•z)) (F (Periodic.qParam (h:ℝ) z))

def Origin (J:ℍ→T) : Prop :=
  ∃F:ℂ→T, Gamma F 0 ∧ Same (F 0) ![0,1,0] ∧
    (∀(i:Fin 3)(n:ℕ), ∃r:ℚ, iteratedDeriv n (fun t => F t i) 0=(r:ℂ)) ∧
    ∀ᶠ z:ℍ in atImInfty, Same (J z) (F (Periodic.qParam 1 z))

structure Diagram (a b:ℂ) (N:ℕ) (J:ℍ→T) : Prop where
  curve : ∀ z:ℍ, Cubic a b (J z)
  local_chart : Local J
  cusps : Ends J
  origin : Origin J
  periodic : ∀ γ:SL(2,ℤ), (N:ℤ)∣γ 1 0 → ∀ z:ℍ, Same (J (γ•z)) (J z)
  varies : ∃ z w:ℍ, ¬Same (J z) (J w)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
