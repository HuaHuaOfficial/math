import ReciprocalSums.Cohomology.CrossMBest
import ReciprocalSums.GaloisActions.CrossGStage
import ReciprocalSums.DescentCohomology.CTSignal

/-! Simultaneous row readings and exact residual order on the split cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Station
open ReciprocalSums.CrossPrime.Triad.Stage ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.DescentCohomology.Station (Sharp)
open PowerSeries Filter Matrix IsLocalRing ReciprocalSums.TameSymbols
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology
open ReciprocalSums.Selmer (Γ Ω)
open ReciprocalSums.RayClassGroups NumberField
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift
open ReciprocalSums.DescentCohomology.Spread (Channels)
open ReciprocalSums.CrossPrime.Triad.Spread (oldProbe newProbe)
variable {r N : ℕ} {α β : ℚ}
    {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup}
    {A : Axes (Geom α β)} {u τ γ : GI} {F : K →+* ℚ_[2]}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit (height r)}
    [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    {g : OddPlaces L N → Γ K}

def Picture (A : Axes (Geom α β)) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (F : K →+* ℚ_[2]) (g : OddPlaces L N → Γ K) (u : GI)
    (r : ℕ) (γ : GI) (ψ : K.fixingSubgroup →* Digit (height r))
    (P : (Channels L N → Sheet) → Prop) : Prop :=
  let a := cutSize r
  let s := project (dir ρ θ (height r))
  let v := project (ψ.comp ρ)
  let D := Spread.shifts α β ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)
  ∃ (σ τ : Bool → Γ K) (l : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom α β)),
    let probes : Channels L N → ReciprocalSums.DescentCohomology.Dual.Char
      (Spread.Strict α β ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)) :=
      Sum.elim (oldProbe g l) (newProbe τ l)
    Pair r ρ σ τ ∧ (ρ (σ false)).val=γ ∧ (ρ (σ true)).val=u*γ*u⁻¹ ∧
    θ (ρ (σ true))=(θ (ρ (σ false)))⁻¹ ∧ ReciprocalSums.DescentCohomology.Transverse.Rule A a l ∧
    ReciprocalSums.DescentCohomology.Wing.Sees D probes ∧ ∀ V, P V ↔ ∀ x, ReciprocalSums.DescentCohomology.Wing.row D probes V x=0

theorem picture (hr : 1≤cutSize r)
    (h : Best.stage A ρ θ F g u r γ ψ) :
    ∃ P, Picture A ρ θ F g u r γ ψ P ∧ Sharp (Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L N)+16) P := by
  obtain ⟨σ,τ,hP,h₀,h₁,h₂,h'⟩ := h
  let a := cutSize r
  have hc : 3≤height r := by unfold cutSize at hr; omega
  have hj : 16*a<2^height r := by
    have hx : height r < 2^height r := Nat.lt_two_pow_self
    change 16*((height r - 1)/17)<2^height r
    omega
  obtain ⟨l,hl,hg⟩ := h' a (show 0<a from hr)
  have e : 16*a-4+4=16*a := by dsimp [a]; omega
  have hp := hg (2*a+1) (height r) (16*a-4) (by dsimp [a]; omega) hc
    (by rw [e]; exact hj)
  rw [e] at hp
  obtain ⟨hs,hr'⟩ := hp
  let s := project (dir ρ θ (height r))
  let v := project (ψ.comp ρ)
  let D := Spread.shifts α β ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)
  let probes : Channels L N → ReciprocalSums.DescentCohomology.Dual.Char
      (Spread.Strict α β ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)) :=
    Sum.elim (oldProbe g l) (newProbe τ l)
  exact ⟨fun V => ∀ x, ReciprocalSums.DescentCohomology.Wing.row D probes V x=0,⟨σ,τ,l,hP,h₀,h₁,h₂,hl,hs,fun _ => Iff.rfl⟩,hr'⟩

end ReciprocalSums.CrossPrime.Triad.Station
end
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
def Signal (s : RadicalFrame α β) (V : Axes (Geom α β)) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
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

set_option maxHeartbeats 2600000 in
theorem signal (s : RadicalFrame α β) (V : Axes (Geom α β)) (hp : d.Prime) (hm : d%16=7)
    (hχ : Cuts (-(d:ℚ)) χ) (hS : ∀ q∈S,q.Prime ∧ ¬q∣2)
    (hf : Coupled s V hχ S) : Signal s V hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  obtain ⟨hF,θ,u,ρ,δ,ω,α₀,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,ha,hg,hJ,
    ht,htr,hv,hvθ,h4,hnext,hcs,hAnc,A₀,u₀,hu₀,L₀,hL₀,hfint,z,hCut,hz,hsz,hOld⟩ := hf
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact ReciprocalSums.EllipticCurves.Center.cut_open χ
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  have hdz : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) :=
    (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hdz).symm
  let : K.fixingSubgroup.Normal := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    unfold cutGroup
    infer_instance
  have hprod := (prod_good hS).1
  refine ⟨hF,θ,u,ρ,δ,ω,α₀,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,ha,hg,hJ,
    ht,htr,hv,hvθ,h4,hnext,hcs,hAnc,A₀,u₀,hu₀,L₀,hL₀,hfint,z,hCut,hz,hsz,?_⟩
  intro F
  obtain ⟨g₀,Q,e,hsep,htest,hD,hstage⟩ := hOld F
  refine ⟨g₀,Q,e,hsep,htest,hD,?_⟩
  let : Fintype (OddPlaces L₀ (product S)) := hfint
  let H := fun (i : ℕ) (P : (Channels L₀ (product S) → Sheet) → Prop) =>
    ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
      (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (ReciprocalSums.RayClassGroups.height (p i))),
      PrimeAt (algebraMap A ZI) δ α₀ h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl α β ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) α β (p i) S ρ θ ψ ∧
      Picture A₀ ρ θ F g₀ u₀ (p i) (g i) ψ P
  apply stream (d:=Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L₀ (product S))+16) H
  filter_upwards [hstage,hv,hnext,hcs.eventually (eventually_ge_atTop 1),
    hpr.eventually (eventually_gt_atTop d),hpr.eventually (eventually_gt_atTop (product S)),
    hpr.eventually (eventually_gt_atTop 2)] with i hi hvi hi4 hci hd' hn' h₂
  obtain ⟨hr,f,x,a,ψ,hP,hex,hψ,hl,hpair,hco,ht',hF'⟩ := hi
  have hs := Best.same_pair s he hρ hθ hK ho hsep hCut hp hm hδ hw heq hprod hr.out
    (Nat.not_dvd_of_pos_of_lt (by decide) h₂) (Nat.not_dvd_of_pos_of_lt hp.pos hd')
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hprod) hn') (ha i).2.2 (v i) hvi hi4 hF'
  obtain ⟨P,hPic,hsharp⟩ := picture hci hs
  exact ⟨P,⟨hr,f,x,a,ψ,hP,hex,hψ,hl,hpair,hco,ht',hPic⟩,hsharp⟩

end ReciprocalSums.CrossPrime.Triad.Stage
end
