import ReciprocalSums.ModularForms.CrossHMast
import ReciprocalSums.DescentCohomology.CTArmada

/-! The cofinal sign is kept with its *geometric* finite-order centre.
No rational descent of the centre is required. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed height)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (same_local)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {N p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O}
    {ψ:cutGroup χ→*Digit h}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {b₀ a₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)}
    {c₁:ReciprocalSums.DescentCohomology.Ink.I (height r)→O} {sm:RadicalFrame α β}
    {hN:1<N} {b':ℕ→ℤ} {D₀:ComplexFrame α β} {shift₀:ℂ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}


def Returns (α β:ℚ) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (a₀:GI) (g₀:G₂)
    (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂) (r:ℕ) [Fact r.Prime]
    (Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ξ:cutGroup χ→*Digit (height r)) (c:ReciprocalSums.DescentCohomology.Ink.I (height r)→O) (Q:Geom α β)
    (φ:((cutField χ).fixingSubgroup)→*Digit (height r)) (V:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom α β) : Prop :=
  (∃s,Signed r s φ) ∧ Extra φ ∧
  (∀(t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
  (∀t:cutGroup χ,∀j,move α β t (V j)=V (j+(ξ t).toAdd)) ∧
  Pulse.Billed (α:=α) (β:=β) g₀ (v (height r)) (height r) (branchMap hs a₀ ξ) Z
    (Triad.branchAt α β a₀ ∘ V) (fun j=>(c j:k₂)) ∧
  (∑j,V j)=(Series.pointTrace (E α β) r-2) • Q

theorem Crew.together {Q:Geom α β}
    (ha:χ b₀=χ a₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hπ:Reverse X.o X.πN π₀) (hp:D₀.Param J hN b' shift₀)
    (hclean:ClearAt J N p) (hb:Allow N b') (hr:Tendsto r₀ U₀ atTop)
    (hQ:Q=oldTrace π₀ X.o X.R (Triad.read ιc J α β))
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z hs n (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₀ i) (W₀ i)) :
    ∃(φ:∀i,((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))
      (V:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom α β),
      ∀ᶠ i in U₀,Returns α β hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q (φ i) (V i):=by
  let P:=fun i=>Returns α β hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q
  have hh:∀ᶠ i in U₀,∃φ V,P i φ V:=by
    filter_upwards [hc,hr.eventually (eventually_gt_atTop N)] with i hi hi'
    have hcop:(r₀ i).Coprime N:=(Fact.out:Nat.Prime (r₀ i)).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hi')
    obtain ⟨φ,V,hφ,hE,hη,hV,hb',ht⟩:=Crew.centre_data ha ho hχ hπ hp hclean hb hcop hi
    rw [←hQ] at ht
    exact ⟨φ,V,hφ,hE,hη,hV,hb',ht⟩
  have hh' (i:ℕ):∃φ V,(∃φ V,P i φ V)→P i φ V:=by
    by_cases h:∃φ V,P i φ V
    · obtain ⟨φ,V,h'⟩:=h
      exact ⟨φ,V,fun _=>h'⟩
    exact ⟨1,0,fun x=>False.elim (h x)⟩
  choose φ V h using hh'
  exact ⟨φ,V,hh.mono h⟩

theorem Returns.killed {Q:Geom α β}
    {φ:∀i,((cutField χ).fixingSubgroup)→*Digit (height (r₀ i))}
    {V:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom α β}
    (hv:∀ᶠ i in U₀,Returns α β hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q (φ i) (V i))
    (ht:IsOfFinAddOrder Q) :
    ∃a w:ℕ,Odd a ∧ ∀ᶠ i in U₀,a • ((2:ℕ)^w • ∑j,V i j)=0:=by
  obtain ⟨k,hk,hq⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  obtain ⟨w,a,ha,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hk.ne'
  refine ⟨a,w,ha,?_⟩
  filter_upwards [hv] with i hi
  rw [hi.2.2.2.2.2,←mul_smul,Nat.mul_comm a,smul_comm (2^w*a:ℕ),hq,smul_zero]

end Pulse
end ReciprocalSums.CrossPrime.Triad
