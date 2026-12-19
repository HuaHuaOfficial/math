import ReciprocalSums.GaloisActions.CrossGSignal
import ReciprocalSums.ModularForms.CrossHGauge
import ReciprocalSums.DescentCohomology.CTGauge

/-! The gauged signal at a fixed cut, with the indicated rational Tate axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.DescentCohomology.Wires (Tag allowance)
open ReciprocalSums.DescentCohomology.Stage (product prod_good)
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Decomposition ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift
open scoped Classical Topology PowerSeries.WithPiTopology

variable {d : ℕ} {α β : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}

open ReciprocalSums.DescentCohomology.Station (Recorded Sharp stream)
open ReciprocalSums.CrossPrime.Triad.Station
open ReciprocalSums.DescentCohomology.Spread (Channels)
def Prism (s : RadicalFrame α β) (V : Axes (Geom α β)) [Fact d.Prime] (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  Nonempty (K →+* ℚ_[2]) ∧
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α₀ : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : K.fixingSubgroup) (v : ℕ → K.fixingSubgroup),
    Visible K.fixingSubgroup S θ ∧ ReciprocalSums.RayClassGroups.Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α₀} ∧ Algebra.norm ℤ α₀=2^h ∧
    Tendsto (fun i => ReciprocalSums.RayClassGroups.height (p i)) atTop atTop ∧ Tendsto p atTop atTop ∧
    (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ.val) ∧ Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ.val)) ∧
    (action V τ.val).det=1 ∧ (action V τ.val).trace≠2 ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (θ (v i))=Multiplicative.ofAdd 4) ∧
    Tendsto (fun i => cutSize (p i)) atTop atTop ∧
    (∃ (ψ : cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (v' : ℕ→cutGroup χ),
       Visible (cutGroup χ) S ψ ∧ (∀ i, (v' i).val=(v i).val) ∧
       (∀ (t:K.fixingSubgroup) (t':cutGroup χ), t.val=t'.val → θ t=ψ t') ∧
       Ray.Gauged χ α β d ψ p v') ∧
    Anchored α β S ρ θ ∧
    ∃ (A₀ : Axes (Geom α β)) (u₀ : GI) (_ : u₀∉K.fixingSubgroup)
      (L₀ : IntermediateField ℚ AA) (_ : NumberField L₀)
      (_ : Fintype (OddPlaces L₀ (product S))) (z : Γ K),
    Cut ρ (bit ρ θ) L₀ ∧ bit ρ θ z=1 ∧
    (∃ x : Old (product S) → K.fixingSubgroup, (∀ q, AbsoluteFrob q.val (x q).val) ∧
       Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L₀ (product S))=4*∑ q, 2^(θ (x q)).toAdd.valuation) ∧
    ∀ F : K →+* ℚ_[2], ∃ (g₀ : OddPlaces L₀ (product S) → Γ K)
      (Q : OddPlaces L₀ (product S) → Ideal ZI)
      (e : OddPlaces L₀ (product S) → OddPlaces L₀ (product S)),
      Separated ρ F ∧ Tests ρ (bit ρ θ) (product S) F Q g₀ ∧
      Deck z ρ (bit ρ θ) (product S) F Q g₀ e ∧
      let r := Fintype.card (Channels L₀ (product S))
      let b := Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L₀ (product S))+16
      ∃ P : ℕ → ((Channels L₀ (product S) → Sheet) → Prop),
        (∀ᶠ i in atTop, (∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
          (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (ReciprocalSums.RayClassGroups.height (p i))),
        PrimeAt (algebraMap A ZI) δ α₀ h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
        Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
        StrictControl α β ρ (p i) S (ψ.comp ρ) ∧
        Towers K (18*Nat.card (Tag K (allowance d S))) α β (p i) S ρ θ ψ ∧
        Picture A₀ ρ θ F g₀ u₀ (p i) (g i) ψ (P i)) ∧ Sharp b (P i)) ∧
        ∀ V : Ultrafilter ℕ, (V:Filter ℕ)≤atTop → Recorded V P b (r+4*r)

theorem lens [Fact d.Prime] (s : RadicalFrame α β) (V : Axes (Geom α β))
    (ha₀:‖(α:ℚ_[2])‖≤1) (hm:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4) (ho:d%8=7)
    (hχ : Cuts (-(d:ℚ)) χ) (h : Signal s V hχ S) : Prism s V hχ S := by
  obtain ⟨hF,θ,u,ρ,δ,ω,α₀,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,
    ha,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,H⟩ := h
  obtain ⟨ψ,v',hψ,hv',hmatch⟩ := ReciprocalSums.DescentCohomology.Stage.along_cut (ReciprocalSums.EllipticCurves.Center.cut_fixing χ) θ v hθ
  refine ⟨hF,θ,u,ρ,δ,ω,α₀,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,
    ha,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,?_⟩,H⟩
  refine Ray.gauge (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne' ha₀ hm
    ⟨hψ.1,hψ.2.2.2.1,hψ.2.2.1⟩ hψ.2.1 hχ ho hpr ?_
  filter_upwards [hv,hnext] with i hvi hn'
  rw [←hmatch (v i) (v' i) (hv' i).symm,hv' i,hvi]
  exact ⟨(ha i).1,(ha i).2.2,hn'⟩

end ReciprocalSums.CrossPrime.Triad.Stage
end
