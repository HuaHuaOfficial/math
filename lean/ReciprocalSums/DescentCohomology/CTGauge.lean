import ReciprocalSums.DescentCohomology.CTSignal
import ReciprocalSums.DescentCohomology.CTRead
import ReciprocalSums.DescentCohomology.CTChosen
import ReciprocalSums.Descent.SplitPrimes.Log

/-!
# One fixed analytic reader, primitive character and sequence of true split primes

The arithmetic sequence is selected by the same true character ψ as
the translated geometric coordinates. The conductor may be fixed before
the tail of primes. The common multiplier on the two signed readings
is arbitrary (e.g. a power of two). No integral extension of the readings
and no formula for the undeleted first coefficient is inferred.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Wheel
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter QSeries.Quay ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

variable {χ:Quad ℚ} {p N n q d r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m ε:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}

local notation "K₂" => ℂ_[2]

variable {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}

theorem Compare.paired_bit [Fact r.Prime] {g:cutGroup χ}
    {Y Z:Disk (𝓞 W) (n+1+d)→Geom m}
    (hc:Compare (n+1) d u ψ r g a Y Z)
    {η:AddChar (ZMod (2^(n+1+d))) K₂} {ζ:AddChar (R (n+1+d)) K₂}
    {θ:AddChar (ZMod (2^(n+1))) K₂}
    (ht : j+16<2^n) (he : (2:ℤ) ∣ pointTrace m r)
    (h4 : shave 3 (ψ g)=Multiplicative.ofAdd 4)
    (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) (hd:Down d (n+1) u η θ)
    (G:Geom m→+K₂) (t:K₂)
    {O:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (h₂ : (2:O)∈maximalIdeal O)
    {π:RootRing O n→+*K₂} (hπ : Function.Injective π) (hθ : θ 1=π (character O n))
    {B B' U:PowerSeries O} (hb : edgeOrder B=j) (hu : IsUnit U)
    (hY : π (specialize h₂ n B)=t * Ray.paired η ζ a G Y)
    (hZ : π (specialize h₂ n B')=π (specialize h₂ n U) * t * Ray.paired η ζ a G Z) :
    edgeOrder B'=↑(j+16:ℕ) := by
  have hn : 3≤n+1 := by
    by_contra! hh
    have he' : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ReciprocalSums.DescentCohomology.Seed.detect (a:=(pointTrace m r:O)) h₂ hπ hθ hn ht h4 ?_ hu hb ?_
  · obtain ⟨x,hx⟩ := he
    rw [hx,Int.cast_mul,Int.cast_ofNat,map_mul,(residue_eq_zero_iff _).mpr h₂,zero_mul]
  have hx : π (specialize h₂ n (PowerSeries.C (pointTrace m r:O)))=(pointTrace m r:K₂) := by
    rw [map_intCast,map_intCast,map_intCast]
  rw [hZ,hY,hx,hc.paired (by omega) hη hζ hd G]
  unfold Ray.factor
  ring

def Gauged (χ:Quad ℚ) (m:ℚ) (p:ℕ) [Fact p.Prime] (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ) : Prop :=
  ∀ (ρ:AA→+*K₂) (δ:ℚ), δ≠0 → ‖(δ:K₂)‖≤1 →
  ∃ G:Geom m→+K₂, Calibrated ρ δ G ∧
  ∀ (N q:ℕ) [NeZero N] [Fact q.Prime] (W:Type) [Field W] [NumberField W]
    [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ) (hN:1<N)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ),
    (∀x:𝓞 W,IsUnit x→x=1∨x= -1) →
    Param M m hN 0 V c → (∀ᶠ z:ℍ in atImInfty,Landing.chart M N z 2≠0) →
    Realized χ m M X ιc →
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd))) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+1+d),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) d u ψ a X ιc M V c D ∧
        ∀ (θ:AddChar (ZMod (2^(n+1))) K₂), θ.IsPrimitive →
        ∃ η:AddChar (ZMod (2^(n+1+d))) K₂, η.IsPrimitive ∧ Down d (n+1) u η θ ∧
          sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0 ∧
          ∀ (O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
            [IsAdicComplete (maximalIdeal O) O] (hi:Irreducible (2:O))
            (κ:O→+*K₂), Function.Injective κ →
          ∃ π:RootRing O n→+*K₂, Function.Injective π ∧
            (∀x:O, π (AdjoinRoot.of (shift O n) x)=κ x) ∧ π (character O n)=θ 1 ∧
          ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
            (P:Split (𝓞 W) (l i))
            (H:Siblings D X.R a P ((2:ℤ_[2])^d*(u.val*(ψ (v i)).toAdd))),
            let Z := H.trace Y
            Compare (n+1) d u ψ (l i) (v i) a Y Z ∧
            ∀ (ζ:AddChar (R (n+1+d)) K₂) (t:K₂) (B B' U:PowerSeries O) (j:ℕ),
              ζ.IsPrimitive → j+16<2^n → edgeOrder B=j → IsUnit U →
              π (specialize (two_mem hi) n B)=t * paired η ζ a G Y →
              π (specialize (two_mem hi) n B')=
                π (specialize (two_mem hi) n U) * t * paired η ζ a G Z →
              edgeOrder B'=↑(j+16:ℕ)

theorem gauge (z : Sample k ε m)
    (hr:Reversed ψ) (hs:Function.Surjective ψ)
    (hχ:Cuts (-(p:ℚ)) χ) (ho:p%8=7) (hl:Tendsto l atTop atTop)
    (hv:∀ᶠ i in atTop, (l i).Prime ∧ AbsoluteFrob (l i) (v i).val ∧
      shave 3 (ψ (v i))=Multiplicative.ofAdd 4) :
    Gauged χ m p ψ l v := by
  intro ρ δ hδ hδ'
  obtain ⟨G,hG⟩ := calibrated z ρ hδ hδ'
  refine ⟨G,hG,?_⟩
  intro N q hN hq W _ _ _ X M ιc hN₁ V c hu hp hsafe h
  obtain ⟨a,ha,d,u,law,k₀,hw⟩ := real_layer z ψ hr hs hχ ho hu hp hsafe h
  obtain ⟨l₀,h₀⟩ := even_point z
  refine ⟨a,ha,d,u,law,k₀,?_⟩
  intro n hn
  obtain ⟨D,hA,hP,C,hT⟩ := hw n hn
  refine ⟨D,hA,hP,?_⟩
  intro θ hθ
  obtain ⟨π,hπ,_,ht⟩ := chosen_dyadic hθ
  have hir : Irreducible (2:ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)
  obtain ⟨η,hη,hd,hf,hb,hz⟩ := hT ℤ_[2] (two_mem hir) K₂ π hπ θ hθ ht.symm
  refine ⟨η,hη,hd,hf,hb,?_⟩
  intro O _ _ _ _ hi κ hκ
  obtain ⟨σ,hσ,hc,he⟩ := chosen_embedding hi hκ hθ
  refine ⟨σ,hσ,hc,he,?_⟩
  filter_upwards [hv,hl.eventually (eventually_gt_atTop C),
    hl.eventually (eventually_gt_atTop l₀)] with i hi' hC hl₀
  letI : Fact (l i).Prime := ⟨hi'.1⟩
  obtain ⟨P,H,Hc,_⟩ := hz (l i) hC (v i) hi'.2.1
  refine ⟨inferInstance,hi'.2.1,P,H,Hc,?_⟩
  intro ζ t B B' U j hζ ht' hb' hu' hY hZ
  exact Hc.paired_bit ht' (h₀ (l i) hl₀ (v i).val hi'.2.1) hi'.2.2
    hη hζ hd G t (two_mem hi) hσ he.symm hb' hu' hY hZ

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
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
def Prism (s : Sample k ε m) [Fact d.Prime] (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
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
    (∃ (ψ : cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (v' : ℕ→cutGroup χ),
       Visible (cutGroup χ) S ψ ∧ (∀ i, (v' i).val=(v i).val) ∧
       (∀ (t:K.fixingSubgroup) (t':cutGroup χ), t.val=t'.val → θ t=ψ t') ∧
       ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray.Gauged χ m d ψ p v') ∧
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


theorem along_cut {H H' : Subgroup GI} (he:H=H') (θ:H→*ReciprocalSums.OnePlace.Dyadic)
    (v:ℕ→H) (h:Visible H S θ) :
    ∃ (ψ : H'→*ReciprocalSums.OnePlace.Dyadic) (v' : ℕ→H'),
       Visible H' S ψ ∧ (∀ i, (v' i).val=(v i).val) ∧
       (∀ (t:H) (t':H'), t.val=t'.val → θ t=ψ t') := by
  subst H'
  exact ⟨θ,v,h,fun _ => rfl,fun _ _ he => congrArg θ (Subtype.ext he)⟩

theorem lens [Fact d.Prime] (s : Sample k ε m) (ho:d%8=7)
    (hχ : Cuts (-(d:ℚ)) χ) (h : Signal s hχ S) : Prism s hχ S := by
  obtain ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,
    ha,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,H⟩ := h
  obtain ⟨ψ,v',hψ,hv',hmatch⟩ := along_cut (ReciprocalSums.EllipticCurves.Center.cut_fixing χ) θ v hθ
  refine ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,
    ha,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,?_⟩,H⟩
  refine ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray.gauge s
    ⟨hψ.1,hψ.2.2.2.1,hψ.2.2.1⟩ hψ.2.1 hχ ho hpr ?_
  filter_upwards [hv,hnext] with i hvi hn'
  rw [←hmatch (v i) (v' i) (hv' i).symm,hv' i,hvi]
  exact ⟨(ha i).1,(ha i).2.2,hn'⟩

set_option maxHeartbeats 1800000 in
theorem prism (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Prism s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := activated s T hS
  have hp:=hc.2.1
  exact ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,lens s (by omega) hχ hf⟩
end ReciprocalSums.DescentCohomology.Stage
end
