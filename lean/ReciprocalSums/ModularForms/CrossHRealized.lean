import ReciprocalSums.ModularForms.CrossHShift

/-! The same measured orbit gives an odd Galois direction with the
original continuous label law and a nonzero Fourier tensor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair (Fans derived_both)
open CM.AxisPair.Ray (Law continuous_law)
open CM.Return.Landing (Model)
open ReciprocalSums.Selmer (Quad Cuts Γ)
open ReciprocalSums.Frobenius (AA)
open NumberField
open scoped Classical Topology TensorProduct nonZeroDivisors
open CM.AxisPair.Ray (anti reversal primitive shift_ne)
open ReciprocalSums.EllipticCurves.TateImage (RealConj)
open scoped ComplexConjugate

namespace Ray
variable {χ:Quad ℚ} {τ:Γ ℚ}

variable {p q N:ℕ} {α β:ℚ} {M:Model}
    {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]

def Realized (χ:Quad ℚ) (α β:ℚ) (M:Model) (X:WithEis W p N q) (ιc:AA→+*ℂ) : Prop :=
  ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
  ∃ d:ℕ, ∃ t:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic,
    ReciprocalSums.OnePlace.Reversed t ∧ Function.Surjective t ∧
    let b := fun g => (2:ℤ_[2])^d * (t g).toAdd
    (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧ Detected α β M X ιc a b

theorem realized [Algebra.IsQuadraticExtension ℤ (𝓞 W)] [NeZero N]
    (X:WithEis W p N q) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) (h:Survives α β M X)
    (ιc:AA→+*ℂ) (hc:∀x:AA,ιc (τ x)=conj (ιc x)) (ht:RealConj τ) :
    Realized χ α β M X ιc := by
  obtain ⟨a,ha,b,hb,hadd,hl,hD⟩ := detected X ho hχ hu h ιc
  have hf : Fans X.πN := by
    obtain ⟨v,hv⟩ := X.marked hu
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hv r hr
    exact ⟨h,P,hP⟩
  have hn := shift_ne X.S ho X.even hf hχ hl
  obtain ⟨d,t,ht',hs,he⟩ := primitive hb hadd hn
  have hr : ReciprocalSums.OnePlace.Reversed t := by
    refine reversal (ht.outside (Fact.out:p.Prime).pos hχ) ht.order ht' ?_
    intro g r hr
    apply Multiplicative.toAdd.injective
    change (t r).toAdd= -(t g).toAdd
    apply mul_left_cancel₀ (pow_ne_zero d (by norm_num : (2:ℤ_[2])≠0))
    rw [mul_neg,←he,←he]
    exact anti X.S ho X.even hu ha hc hl g r hr
  have he' : b = fun g => (2:ℤ_[2])^d * (t g).toAdd := funext he
  exact ⟨a,ha,d,t,hr,hs,he' ▸ hl,he' ▸ hD⟩

open ReciprocalSums.OnePlace in
theorem synchronized {X:WithEis W p N q} {ιc:AA→+*ℂ} (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (h:Realized χ α β M X ιc)
    (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (hr:Reversed ψ) (hs:Function.Surjective ψ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      let b := fun g => (2:ℤ_[2])^d*(u.val*(ψ g).toAdd)
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧ Detected α β M X ιc a b := by
  obtain ⟨a,ha,d,t,ht,hs',he⟩ := h
  obtain ⟨u,rfl⟩ := (cut_universal hχ (Fact.out:p.Prime) ho).unit hr hs ht hs'
  exact ⟨a,ha,d,u,he⟩

end Ray
end ReciprocalSums.CrossPrime.Triad
