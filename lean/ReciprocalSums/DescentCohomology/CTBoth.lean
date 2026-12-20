import ReciprocalSums.DescentCohomology.CTPivot
import ReciprocalSums.DescentCohomology.CTAngle

/-!
# One set of cofinal specializations in the same arithmetic situation

There is no second choice of field, of the split prime, of an
anticyclotomic line, or of the tame character. In fact the two
inertia probes work before *any* precision is chosen.
-/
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

def product (S : Finset ℕ) := ∏ q∈S,q

theorem prod_good (hS : ∀ q∈S, q.Prime ∧ ¬q∣2) :
    product S≠0 ∧ divisors (product S)⊆S := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero),?_⟩
  rw [divisors,product,Nat.primeFactors_prod (fun p hp => (hS p hp).1)]
  exact Finset.erase_subset _ _

theorem two_sides (hK : K.fixingSubgroup.index=2) :
    ∃ u : GI, u∉K.fixingSubgroup := by
  by_contra! h
  have ht : K.fixingSubgroup=⊤ := top_unique fun g _ => h g
  rw [ht,Subgroup.index_top] at hK
  omega

section Side
variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {δ ω α x₀ : 𝓞 K} {γ u : GI} {F : K →+* ℚ_[2]}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit (height r)}
    [Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    {Q : OddPlaces L N → Ideal ZI} {g : OddPlaces L N → Γ K}
    {e : OddPlaces L N → OddPlaces L N} {z : Γ K}

def Faces (A : Axes (Geom m)) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (F : K →+* ℚ_[2]) (g : OddPlaces L N → Γ K) (u : GI)
    (r : ℕ) (γ : GI) (ψ : K.fixingSubgroup →* Digit (height r)) : Prop :=
  ∃ σ τ : Bool → Γ K, Pair r ρ σ τ ∧ (ρ (σ false)).val=γ ∧
    (ρ (σ true)).val=u*γ*u⁻¹ ∧ θ (ρ (σ true))=(θ (ρ (σ false)))⁻¹ ∧
    ∀ a, ∃ V : Fin 2 → Dual.Char (Geom m), Transverse.Rule A a V ∧
    ∀ (b c j : ℕ), 2≤c → j+4<2^height r →
      Spread.Hinged m A V ρ F r a (b+1) (j+4)
        (project (dir ρ θ c)) (project (ψ.comp ρ)) σ τ g

theorem face (s : Sample k ε m) (A : Axes (Geom m))
    (hop : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines i ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hS : ∀ q∈S,q.Prime ∧ ¬q∣2) (eN : N=product S)
    (hz : Separated ρ F) (ht : Label.Tests ρ (bit ρ θ) N F Q g)
    (hD : Label.Deck z ρ (bit ρ θ) N F Q g e) (hu : u∉K.fixingSubgroup)
    (hr : d<r) (hmr : bad m < r) (hF : AbsoluteFrob r γ)
    (hp : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x₀)
    (hψ : Signed r w ψ) :
    Faces A ρ θ F g u r γ ψ := by
  have hδ' : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by
    rw [←map_pow,hδ,map_neg,map_natCast]
  have hg : γ∈K.fixingSubgroup := by rw [hb]; exact hp.fixed δ
  have ho : ¬r∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn : ¬r∣d := Nat.not_dvd_of_pos_of_lt hd.pos hr
  have hbad : ¬r∣bad m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (bad_ne s)) hmr
  obtain ⟨σ,τ,hP,hσ,hτ⟩ := pair_exists he hc he.bijective.2 hδ' hb hu hg hp.prime ho hn hF
  refine ⟨σ,τ,hP,hσ,hτ,hθ.2.2.1 u hu _ _ (by rw [hτ,hσ]),fun a => ?_⟩
  obtain ⟨V,hV⟩ := Transverse.choose_basis A a
  refine ⟨V,hV,fun b c j hc' hj => ?_⟩
  obtain ⟨hN,hsub⟩ : N≠0 ∧ divisors N⊆S := eN.symm ▸ prod_good hS
  have hb' := hψ.scalar_bound hop he hc hd hm hd7 hδ hw hp (by omega)
  exact Spread.arithmetic s hψ hop he hc hθ hS eN hp hb' hj hc' hN hsub hz ht hD
    ho hbad hP hV

end Side


/-- Only a change of the proof that the two subgroups are equal.
No equidistribution assertion is added. -/
theorem alignment [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {H : Subgroup GI} {δ ω : 𝓞 K}
    (e : 𝓞 K →+* ZI) (heq : H=ReciprocalSums.Frobenius.base (e δ))
    (s : Sample k ε m) (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q)
    {φ : H →* ReciprocalSums.OnePlace.Dyadic} (hθ : Visible H S φ)
    (c : GI) (hc : c ∉ H) :
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  let L := H
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (φ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (φ (v i))=Multiplicative.ofAdd 4) ∧
    (J_matrix s τ.val).det=1 ∧ (J_matrix s τ.val).trace≠2 := by
  subst H
  exact Angle.primes e s hd hm hd7 hδ hω hS hθ c hc

def Coupled (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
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
      ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ ∧
      Faces A₀ ρ θ F g₀ u₀ (p i) (g i) ψ

set_option maxHeartbeats 2500000 in
theorem couple (s : Sample k ε m) (hp : d.Prime) (hm : d%16=7)
    (hp7 : 7<d) (hχ : Cuts (-(d:ℚ)) χ) (hS : ∀ q∈S,q.Prime ∧ ¬q∣2)
    (hBad : divisors (bad m) ⊆ S) (hsmall : ∀ p∈S, p<d)
    (hM : CutMatrix s hχ S)
    (hv : ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ)
    (ht : StrictFamily m hχ S) : Coupled s hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  have hv' : ∃ θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic, Visible K.fixingSubgroup S θ := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact hv
  obtain ⟨θ,hθ⟩ := hv'
  obtain ⟨u,ρ,he,hρ,hbij,hfamily⟩ := ht
  obtain ⟨δ,ω,hδ,hw,_⟩ := hM
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact ReciprocalSums.EllipticCurves.Center.cut_open χ
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  have hz : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) :=
    (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hz).symm
  obtain ⟨u₀,hu₀⟩ := two_sides hK
  have htest : ∀ q∈S, Tested d q := fun q h =>
    ⟨(hS _ h).1,(hS _ h).2,(hsmall _ h).ne⟩
  obtain ⟨α,p,g,τ,v,hα,hN,ha,hpr,hn,hnew,hg,hJ,hat,hlim,h4,hnext,hdet,htr⟩ :=
    alignment (algebraMap (𝓞 K) ZI) heq s hp hm hp7 hδ hw htest hθ u₀ hu₀
  have hdeg := tame_height (fun i => (ha i).1) hn
  have hAnc := anchor s hp hm hp7 hχ he hρ hθ
  obtain ⟨_,_,_,hF,hfl⟩ := ReciprocalSums.Arithmetic.Scalar.cut_localization hp hm hp7 hχ
  obtain ⟨A₀⟩ := axes_of_frame (ReciprocalSums.Shear.sample_frame s)
  refine ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,ha,hg,hJ,
    hdet,htr,hat,hlim,h4,hnext,cutSize_grows hdeg,
    hAnc,A₀,u₀,hu₀,?_⟩
  obtain ⟨_,_,_,_,L₀,hL₀,z,hCut,hz',hOld⟩ := hAnc
  obtain ⟨hprod,hsub⟩ := prod_good hS
  let : Finite (OddPlaces L₀ (product S)) := finite_places hprod
  let hfint := Fintype.ofFinite (OddPlaces L₀ (product S))
  refine ⟨L₀,hL₀,hfint,z,hCut,hz',?_,?_⟩
  · letI : Fintype (OddPlaces L₀ (product S)) := hfint
    letI : K.fixingSubgroup.Normal := by
      rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
      unfold cutGroup
      infer_instance
    choose t h₁ _h₂ using fun q : Old (product S) => (hθ.2.2.2.2.2 q.val (hsub q.prop)).2.2
    refine ⟨t,h₁,?_⟩
    change Fintype.card (Bool × OddPlaces L₀ (product S)) = _
    rw [Fintype.card_prod,Fintype.card_bool,←Nat.card_eq_fintype_card,
      Decomposition.count he hCut hθ hK hprod hsub t h₁]
    ring
  intro F
  have hsep : Separated ρ F := fun _ => base_zero ho he hρ (hfl F).1
  obtain ⟨_,Q,g₀,e,htest,hD,_⟩ := hOld (product S) hprod hsub F
  refine ⟨g₀,Q,e,hsep,htest,hD,?_⟩
  filter_upwards [hnew,hn 4,hpr.eventually (eventually_gt_atTop d),
    hpr.eventually (eventually_gt_atTop (bad m))] with y hy hy' hd hbad
  obtain ⟨hr,f,x,hP⟩ := hy
  obtain ⟨a,ψ,hex,hψ,hl,_,hpair,_,hco⟩ := hfamily δ ω α hδ hw (p y) (g y) f x hP
  refine ⟨hr,f,x,a,ψ,hP,hex,hψ,hl,hpair θ hθ,hco,?_,?_⟩
  · exact lift s he hρ hbij hS hBad hz heq hθ hψ hco
      (realize s.gates.1 s.gates.2.1 hp hm hp7 hS hδ hw heq he hρ hP
        (precision hr.out hy') hco)
  letI : Fintype (OddPlaces L₀ (product S)) := hfint
  exact face s A₀ ho he hρ hθ hp hm hp7 hδ hw heq hS rfl hsep htest hD hu₀ hd hbad
    (ha y).2.2 hP hψ

set_option maxHeartbeats 2200000 in
theorem same_sample (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Coupled s hχ B := by
  have hS' : ∀ p ∈ S ∪ divisors (bad m), p.Prime ∧ ¬p∣2 :=
    fun p h => (Finset.mem_union.mp h).elim (hS p) (divisors_spec p)
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,_,hv,_,ht⟩ := sample_strict s T hS'
  refine ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,couple s hd.out hc.2.1 h7 hχ ?_ ?_ (fun q h => (hb q h).1) hM hv ht⟩
  · intro p h
    exact (Finset.mem_union.mp h).elim (hS' p) (divisors_spec p)
  exact fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))

end ReciprocalSums.DescentCohomology.Stage
end
