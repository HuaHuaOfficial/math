import ReciprocalSums.DescentCohomology.CTStation

/-!
# Exact arithmetic signal, including the branch with two moving translations

The original elliptic sample is not varied at any stage. The same
two inertial probes are used for every tested row at a given prime;
all inverse-limit determinants are genuine limits. The residue order
is old plus sixteen, without a conjectural principality step.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Station
open ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Glue
open PowerSeries Filter Matrix IsLocalRing ReciprocalSums.TameSymbols
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology

variable {J : Type} [Fintype J] [DecidableEq J]

def Sharp (d : ℕ) (P : (J → Sheet) → Prop) : Prop :=
  let r := Fintype.card J
  (∀ V : Board J, (∀ j, P (V j)) → X^d ∣ under (edge V.det)) ∧
  ∃ R : Board J, (∀ j, P (R j)) ∧ Tip.Start d (under (edge R.det)) ∧
    coeff (r+4*r) (Nine.residual R.det)=1

theorem stream {d : ℕ} (G : ℕ → ((J → Sheet) → Prop) → Prop)
    (h : ∀ᶠ i in atTop, ∃ P, G i P ∧ Sharp d P) :
    let r := Fintype.card J
    ∃ P : ℕ → ((J → Sheet) → Prop),
      (∀ᶠ i in atTop, G i (P i) ∧ Sharp d (P i)) ∧
      ∀ V : Ultrafilter ℕ, (V:Filter ℕ)≤atTop → Recorded V P d (r+4*r) := by
  have he (i : ℕ) : ∃ P, (∃ Z, G i Z ∧ Sharp d Z) → G i P ∧ Sharp d P := by
    by_cases hh : ∃ Z, G i Z ∧ Sharp d Z
    · obtain ⟨Z,hZ⟩ := hh
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨fun _ => False, fun h' => (hh h').elim⟩
  choose P hP using he
  have hw := h.mono fun i hi => hP i hi
  refine ⟨P,hw,fun V hV => ?_⟩
  apply record
  exact (hw.filter_mono hV).mono fun i hi => hi.2

open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves NumberField
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift
open ReciprocalSums.DescentCohomology.Spread (Channels oldProbe newProbe)
variable {k r N : ℕ} {ε m : ℚ}
    {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup}
    {A : Axes (Geom m)} {u τ γ : GI} {F : K →+* ℚ_[2]}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit (height r)}
    [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    {g : OddPlaces L N → Γ K}

def Picture (A : Axes (Geom m)) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (F : K →+* ℚ_[2]) (g : OddPlaces L N → Γ K) (u : GI)
    (r : ℕ) (γ : GI) (ψ : K.fixingSubgroup →* Digit (height r))
    (P : (Channels L N → Sheet) → Prop) : Prop :=
  let a := cutSize r
  let s := project (dir ρ θ (height r))
  let v := project (ψ.comp ρ)
  let D := Spread.shifts m ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)
  ∃ (σ τ : Bool → Γ K) (l : Fin 2 → Dual.Char (Geom m)),
    let probes : Channels L N → Dual.Char
      (Spread.Strict m ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)) :=
      Sum.elim (oldProbe g l) (newProbe τ l)
    Pair r ρ σ τ ∧ (ρ (σ false)).val=γ ∧ (ρ (σ true)).val=u*γ*u⁻¹ ∧
    θ (ρ (σ true))=(θ (ρ (σ false)))⁻¹ ∧ Transverse.Rule A a l ∧
    Wing.Sees D probes ∧ ∀ V, P V ↔ ∀ x, Wing.row D probes V x=0

theorem picture (hr : 1≤cutSize r)
    (h : Best.stage A ρ θ F g u r γ ψ) :
    ∃ P, Picture A ρ θ F g u r γ ψ P ∧ Sharp (Fintype.card (Cycle.Axis L N)+16) P := by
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
  let D := Spread.shifts m ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)
  let probes : Channels L N → Dual.Char
      (Spread.Strict m ρ s v (away ρ (N*r)) F a (2*a+1) (16*a)) :=
    Sum.elim (oldProbe g l) (newProbe τ l)
  exact ⟨fun V => ∀ x, Wing.row D probes V x=0,⟨σ,τ,l,hP,h₀,h₁,h₂,hl,hs,fun _ => Iff.rfl⟩,hr'⟩

end ReciprocalSums.DescentCohomology.Station
end
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Decomposition ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift
open scoped Classical Topology PowerSeries.WithPiTopology

variable {k d N r : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}

open ReciprocalSums.DescentCohomology.Station
open ReciprocalSums.DescentCohomology.Spread (Channels)
def Signal (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  Nonempty (K →+* ℚ_[2]) ∧
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : K.fixingSubgroup) (v : ℕ → K.fixingSubgroup),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto (fun i => height (p i)) atTop atTop ∧ Tendsto p atTop atTop ∧
    (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ.val) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val)) ∧
    (J_matrix s τ.val).det=1 ∧ (J_matrix s τ.val).trace≠2 ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (θ (v i))=Multiplicative.ofAdd 4) ∧
    Tendsto (fun i => cutSize (p i)) atTop atTop ∧
    Anchored m S ρ θ ∧
    ∃ (A₀ : Axes (Geom m)) (u₀ : GI) (_ : u₀∉K.fixingSubgroup)
      (L₀ : IntermediateField ℚ AA) (_ : NumberField L₀)
      (_ : Fintype (OddPlaces L₀ (product S))) (z : Γ K),
    Cut ρ (bit ρ θ) L₀ ∧ bit ρ θ z=1 ∧
    (∃ x : Old (product S) → K.fixingSubgroup, (∀ q, AbsoluteFrob q.val (x q).val) ∧
       Fintype.card (Cycle.Axis L₀ (product S))=4*∑ q, 2^(θ (x q)).toAdd.valuation) ∧
    ∀ F : K →+* ℚ_[2], ∃ (g₀ : OddPlaces L₀ (product S) → Γ K)
      (Q : OddPlaces L₀ (product S) → Ideal ZI)
      (e : OddPlaces L₀ (product S) → OddPlaces L₀ (product S)),
      Separated ρ F ∧ Tests ρ (bit ρ θ) (product S) F Q g₀ ∧
      Deck z ρ (bit ρ θ) (product S) F Q g₀ e ∧
      let r := Fintype.card (Channels L₀ (product S))
      let b := Fintype.card (Cycle.Axis L₀ (product S))+16
      ∃ P : ℕ → ((Channels L₀ (product S) → Sheet) → Prop),
        (∀ᶠ i in atTop, (∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
          (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
        PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
        Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
        StrictControl m ρ (p i) S (ψ.comp ρ) ∧
        Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ ∧
        Picture A₀ ρ θ F g₀ u₀ (p i) (g i) ψ (P i)) ∧ Sharp b (P i)) ∧
        ∀ V : Ultrafilter ℕ, (V:Filter ℕ)≤atTop → Recorded V P b (r+4*r)

set_option maxHeartbeats 2600000 in
theorem signal (s : Sample k ε m) (hp : d.Prime) (hm : d%16=7)
    (hχ : Cuts (-(d:ℚ)) χ) (hS : ∀ q∈S,q.Prime ∧ ¬q∣2)
    (hf : Coupled s hχ S) : Signal s hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  obtain ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,ha,hg,hJ,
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
  refine ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,ha,hg,hJ,
    ht,htr,hv,hvθ,h4,hnext,hcs,hAnc,A₀,u₀,hu₀,L₀,hL₀,hfint,z,hCut,hz,hsz,?_⟩
  intro F
  obtain ⟨g₀,Q,e,hsep,htest,hD,hstage⟩ := hOld F
  refine ⟨g₀,Q,e,hsep,htest,hD,?_⟩
  let : Fintype (OddPlaces L₀ (product S)) := hfint
  let H := fun (i : ℕ) (P : (Channels L₀ (product S) → Sheet) → Prop) =>
    ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
      (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ ∧
      Picture A₀ ρ θ F g₀ u₀ (p i) (g i) ψ P
  apply stream (d:=Fintype.card (Cycle.Axis L₀ (product S))+16) H
  filter_upwards [hstage,hv,hnext,hcs.eventually (eventually_ge_atTop 1),
    hpr.eventually (eventually_gt_atTop d),hpr.eventually (eventually_gt_atTop (product S)),
    hpr.eventually (eventually_gt_atTop 2)] with i hi hvi hi4 hci hd' hn' h₂
  obtain ⟨hr,f,x,a,ψ,hP,hex,hψ,hl,hpair,hco,ht',hF'⟩ := hi
  have hs := Best.same_pair s he hρ hθ hK ho hsep hCut hp hm hδ hw heq hprod hr.out
    (Nat.not_dvd_of_pos_of_lt (by decide) h₂) (Nat.not_dvd_of_pos_of_lt hp.pos hd')
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hprod) hn') (ha i).2.2 (v i) hvi hi4 hF'
  obtain ⟨P,hPic,hsharp⟩ := picture hci hs
  exact ⟨P,⟨hr,f,x,a,ψ,hP,hex,hψ,hl,hpair,hco,ht',hPic⟩,hsharp⟩

set_option maxHeartbeats 1800000 in
theorem activated (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Signal s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := same_sample s T hS
  refine ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,signal s hd.out hc.2.1 hχ ?_ hf⟩
  intro p h
  rcases Finset.mem_union.mp h with h | h
  · exact (Finset.mem_union.mp h).elim (hS p) (divisors_spec p)
  exact divisors_spec p h
end ReciprocalSums.DescentCohomology.Stage
end
