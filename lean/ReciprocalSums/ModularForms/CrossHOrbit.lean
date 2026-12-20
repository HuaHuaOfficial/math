import ReciprocalSums.ModularForms.CrossHPrimitive
import ReciprocalSums.ModularForms.CrossHShift
import ReciprocalSums.Descent.ComplexMultiplication.CMPrimitive

/-! Uniform survival of the true CM orbit on the specified
three-root elliptic curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.AxisPair CM.Tate CM.Velu CM.Dyadic CM.Return CM.QSeries
open CM.Return.Landing (Model)
open ReciprocalSums.QuadraticOrders NumberField
open scoped Classical Topology nonZeroDivisors TensorProduct MatrixGroups

variable {p N q:ℕ} {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]
    {M:Model} {α β δ:ℚ} (F:ComplexFrame α β)

theorem true_orbit [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    [NeZero N] (X:WithEis W p N q)
    (hp:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (hratio:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4) (hc:(tame N).toList.prod^2 ∣ N) :
    Triad.Survives α β M X := by
  obtain ⟨b,hb⟩ := X.marked hu
  obtain ⟨a,ha,hsh⟩ := X.shifts hb hu
  have hf : Fans X.πN := by
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hb r hr
    exact ⟨h,P,hP⟩
  obtain ⟨k,hk⟩ := F.primitive_group (q:=q) hN hα hβ hab support hm hd hδ h hratio X.S X.o hp hf hu hc
  let b' : ℕ→ℤ_[2] := fun r => -b r
  have hb' : ∀r∈tame N, b' r≠0 := by
    intro r hr
    obtain ⟨_,_,_,_,_,hne⟩ := hb r hr
    exact neg_ne_zero.mpr hne
  refine ⟨a,ha,max k (charge b' (tame N).toList),?_⟩
  intro n hn
  obtain ⟨D,σ,τ,hact⟩ := hsh (n+2)
  let ψ := fun r => (σ r).symm
  have hψ : Acts D X.πN X.R ψ := by
    intro r hr
    obtain ⟨h,P,hP,hd',_⟩ := hact r hr
    refine ⟨b r,?_⟩
    rw [twig,dite_eq_left h,show Head.part X.πN h=P.l from hP.symm]
    exact hd'
  have ht : ∀r∈tame N, ∀d, coord a (ψ r d)=coord a d + red (n+2) (b' r) := by
    intro r hr d
    obtain ⟨_,_,_,_,_,hv,_⟩ := hact r hr
    have h := hv (ψ r d)
    rw [show σ r (ψ r d)=d by simp [ψ]] at h
    rw [show b' r= -b r from rfl,map_neg,← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq).mpr h.symm
  have hcharge := ((le_max_right k (charge b' (tame N).toList)).trans hn).trans_lt n.lt_two_pow_self
  exact ⟨D,fun ιc => hk n ((le_max_left _ _).trans hn) D X.R ιc ψ hψ a b' hb' ht hcharge⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
