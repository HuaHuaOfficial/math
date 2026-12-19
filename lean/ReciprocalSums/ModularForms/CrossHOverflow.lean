import ReciprocalSums.GaloisActions.CrossGStage
import ReciprocalSums.DescentCohomology.CTDeluge

/-! Strict rows and bounded overflow on the original three-root curve. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.DescentCohomology.Radial (phase)
open ReciprocalSums.DescentCohomology.Scarcity (Axis Pencil sheet_pencil)
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups (height)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology PowerSeries.WithPiTopology
open ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.CrossPrime.Triad.Relative (Leaf)

section Native
namespace Radial
variable {K:Type} [Field K] {n:ℕ}

abbrev Tape (m D:K) {n:ℕ} (p:Polynomial (Store n)):=Γ K→AdjoinRoot p→+Geom m D

structure Strict (m D:K) (s v:Γ K→ℕ) (I:Set (Γ K)) (F:K→+*ℚ_[2])
    (p:Polynomial (Store n)) (e:ℕ) (X:Tape m D p):Prop where
  capped : ∀g x,(2:ℕ)^e • X g x=0
  continuousAt : ∀x,Loc (fun g=>X g x)
  outside : ∀g∈I,X g=0
  strict : ∀g,X (resGal F g)=0
  rule : ∀g f x,X (g*f) x=X g x+Artin.act m D g (X f (phase p s v g*x))

end Radial
end Native

variable {K:IntermediateField ℚ AA} {r n d e:ℕ} {α β:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}

namespace Scarcity
abbrev Size (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) : ℕ :=
  let a:=cutSize r
  Nat.card (Leaf (α:K) (β:K) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a a (16*a))

end Scarcity

namespace Watch
theorem at_linear {B:Mat d} {T:Set (Mat d)} (h:AtMatrix K α β r S ρ θ ψ F d B T):
    ∃ A:Axis (Fin d),B=Pencil A := by
  obtain ⟨_,_,e₀,_,g,k,_,_,hb,_⟩:=h
  rw [hb]
  exact sheet_pencil (Wires.block e₀) g k
end Watch

namespace Radial

def Supply (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2])
    (q:Polynomial (Store n)) (e t:ℕ) : Prop :=
  ∃ X:Fin (2^(e*(2^n*t)))→Tape (α:K) (β:K) q,Function.Injective X ∧
    ∀x,Strict (α:K) (β:K) (Artin.project (qθ ρ θ r)) (Artin.project (ψ.comp ρ)) (outside ρ r S) F q (e+1) (X x)

theorem Supply.less {q:Polynomial (Store n)} {a b:ℕ}
    (hy:Supply α β S ρ θ r ψ F q e a) (hle:b≤a) : Supply α β S ρ θ r ψ F q e b := by
  obtain ⟨X,hY,hZ⟩:=hy
  have hc:Fintype.card (Fin (2^(e*(2^n*b))))≤Fintype.card (Fin (2^(e*(2^n*a)))):=by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle))
  obtain ⟨ι⟩:=Function.Embedding.nonempty_of_card_le hc
  exact ⟨X ∘ ι,hY.comp ι.injective,fun x=>hZ _⟩

def BoundedOverflow {ι:Type} (d:ℕ) (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (q:ι→ℕ) (φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i)))
    (F:K→+*ℚ_[2]) (V:Ultrafilter ι) (n:ℕ) (Y Z:ArithmeticFiber n) : Prop :=
  Y≠0 ∧ Z≠0 ∧ ∃p:ArithmeticFiber n,Prime p ∧ (Ideal.span {p}).height=1 ∧ Nonempty (Lens p) ∧
    ∀Q:Lens p,0<Q.test.natDegree ∧ Q.test.natDegree≤d ∧
      multiplicity p Y+multiplicity p Z<d ∧
      Q.test.natDegree*(multiplicity p Y+multiplicity p Z+1)≤d ∧
      ∀ᶠ j:ℕ in atTop,∀e:ℕ,∀ᶠ i in V,
       Supply α β S ρ θ (q i) (φ i) F (Q.raised j) e
         (Q.test.natDegree*(multiplicity p Y+multiplicity p Z+1))
end Radial


end ReciprocalSums.CrossPrime.Triad
end
