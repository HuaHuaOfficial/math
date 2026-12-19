import ReciprocalSums.LevelStructures.CrossKGerm
import ReciprocalSums.LevelStructures.CrossKAxes

/-! Actual analytic coordinate and projective target of the three-root model.
All cusp and period equations refer to this one model. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.CrossPrime.Triad
open WeierstrassCurve
open scoped Classical

def leg {R : Type} [CommRing R] (a b:R) : Projective R := ⟨0,-(a+b),0,a*b,0⟩

theorem leg_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b:R)
    {u v:S} (hu:f a=u) (hv:f b=v) : (leg a b).map f=leg u v := by
  ext <;> simp [leg,Projective.map,hu,hv]

abbrev toPoint {k:Type} [Field k] {u v:k} (p:Fin 3 → k) : Points u v :=
  Projective.Point.toAffine (leg u v) p

namespace ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model coords bothJ chart)
open UpperHalfPlane Filter
open scoped MatrixGroups

variable {α β:ℚ} (D:ComplexFrame α β) {N:ℕ}

def arg (α β:ℚ) (N:ℕ) (b:ℕ→ℤ) (c z:ℂ) :=
  c * Series.eichler (E α β) N b z

def Param (M:Model) {N:ℕ} (hN:1<N) (b:ℕ→ℤ) (c:ℂ) : Prop :=
  ∀ z:ℍ, let v:=coords M (bothJ hN z)
    (leg (α:ℂ) (β:ℂ)).Equation v ∧
    ((leg (α:ℂ) (β:ℂ)).Nonsingular v →
      toPoint (u:=(α:ℂ)) (v:=(β:ℂ)) v = D.periodMap (arg α β N b c z))

def Modular (N:ℕ) (b:ℕ→ℤ) (δ:ℚ) : Prop :=
  ∀ γ:SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z:ℍ,
    arg α β N b ((δ:ℂ)/D.r) ↑(γ•z) - arg α β N b ((δ:ℂ)/D.r) ↑z ∈ D.L.lattice

def Match (M:Model) (N:ℕ) (b:ℕ→ℤ) (δ:ℚ) : Prop := ∀ᶠ z:ℍ in atImInfty,
  chart M N z 2≠0 ∧
  chart M N z 0=chart M N z 2 * D.x (arg α β N b ((δ:ℂ)/D.r) z) ∧
  chart M N z 1=chart M N z 2 * D.y (arg α β N b ((δ:ℂ)/D.r) z)

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
