import ReciprocalSums.DescentCohomology.CTMeter

/-!
# Equality of the two actual residual counts
The prime tail is cofinal at each fixed n; no exclusion of one fixed finite
set valid at all n is asserted.  The analytic reader and component of the
class coordinate are chosen before n.  The old polynomial occurs before
any finite character, and the displaced polynomial before its evaluation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Quay QSeries.Wheel QSeries.Jet
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

local notation "K₂" => ℂ_[2]

variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m ε δ:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {L:PeriodPair} {α β:ℂ} {σ:ℂ→+*K₂}


def Sound (n j:ℕ) (u:ℤ_[2]ˣ) (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom m→+K₂)
    (Y:Disk (𝓞 W) (n+1)→Geom m) (B:PowerSeries ℤ_[2]) : Prop :=
  edgeOrder B=j ∧ ∀ {θ η:AddChar (ZMod (2^(n+1))) K₂} {π:RootRing ℤ_[2] n→+*K₂}
    {ζ:AddChar (R (n+1)) K₂},θ.IsPrimitive → η.IsPrimitive → ζ.IsPrimitive →
    Down 0 (n+1) u η θ → Positioned π θ →
    π (specialize (two_mem two_adic_irreducible) n B)=paired η ζ a G Y

def Metered (χ:Quad ℚ) (m δ:ℚ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ) (j:ℕ)
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ σ:ℂ→+*K₂, (∀ x, σ (X.o.i x)=incl (X.S.e x)) ∧
  ∃ G:Geom m→+K₂, Calibrated (σ.comp ιc) δ G ∧
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^0*(u.val*(ψ g).toAdd))) ∧
      ∀ᶠ n:ℕ in atTop, j+16<2^n ∧ ∃ D:Fibre X.S.e X.o (n+1),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        SignedDisk X M ιc σ δ G a D ∧
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) 0 u ψ a X ιc M V c D ∧
        ∃ B:PowerSeries ℤ_[2], Sound n j u a G Y B ∧
        (∀ θ:AddChar (ZMod (2^(n+1))) K₂, θ.IsPrimitive →
          ∃ η:AddChar (ZMod (2^(n+1))) K₂, η.IsPrimitive ∧ Down 0 (n+1) u η θ ∧
            sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0) ∧
        ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
          (P:Split (𝓞 W) (l i))
          (H:Siblings D X.R a P ((2:ℤ_[2])^0*(u.val*(ψ (v i)).toAdd))),
          let Z := H.trace Y
          Compare (n+1) 0 u ψ (l i) (v i) a Y Z ∧
            Sound n (j+16) u a G Z (afterSplit n (pointTrace m (l i)) (ψ (v i)) B)

private theorem angle_root (n:ℕ) :
    ∃ θ:AddChar (ZMod (2^n)) K₂, θ.IsPrimitive := by
  obtain ⟨_,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^n)
  exact ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩

theorem Moored.metered (s:Sample k ε m)
    (ho:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {b:ℕ→ℤ_[2]} (hb:X.Marked b)
    (hl:Tendsto l atTop atTop)
    (hv:∀ᶠ i in atTop, (l i).Prime ∧ AbsoluteFrob (l i) (v i).val ∧
      shave 3 (ψ (v i))=Multiplicative.ofAdd 4)
    (h:Moored χ m δ ψ l v X M ιc V c) :
    Metered χ m δ ψ l v (2*charge (fun r=> -b r) (tame N).toList) X M ιc V c := by
  obtain ⟨σ,hσ,G,hG,a,ha,u,law,k₀,hall⟩ := h
  obtain ⟨l₀,hl₀⟩ := even_point s
  refine ⟨σ,hσ,G,hG,a,ha,u,law,?_⟩
  let j := 2*charge (fun r=> -b r) (tame N).toList
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop (j+16)] with n hn hn'
  have ht : j+16<2^n := lt_of_le_of_lt hn' (Nat.lt_two_pow_self)
  obtain ⟨D,hdisk,hA,hP,hT⟩ := hall n hn
  let Y := read ιc M m ∘ D.genuine X.πN X.R
  have hk : j<2^n := by omega
  have hold := hdisk.old ho hu hχ hs
    (v':=fun g=>(2:ℤ_[2])^0*(u.val*(ψ g).toAdd)) law hσ hG hb hk
  obtain ⟨B,hB⟩ := hold.meter (two_mem two_adic_irreducible) hk u
  obtain ⟨θ₀,hθ₀⟩ := angle_root (n+1)
  obtain ⟨ζ₀,hζ₀⟩ := angle_root (n+1+2)
  obtain ⟨η₀,hη₀,hd₀,_⟩ := hT θ₀ hθ₀
  obtain ⟨π₀,hπ₀⟩ := positioned hθ₀
  obtain ⟨hoB,heB⟩ := hB hθ₀ hη₀ hζ₀ hd₀ hπ₀
  refine ⟨ht,D,hdisk,hA,hP,B,⟨hoB,?_⟩,?_,?_⟩
  · intro θ η π ζ hθ hη hζ hd hπ
    exact (hB hθ hη hζ hd hπ).2
  · intro θ hθ
    obtain ⟨η,hη,hd,h₁,h₂,_⟩ := hT θ hθ
    exact ⟨η,hη,hd,h₁,h₂⟩
  obtain ⟨C,_,_,hpack⟩ := hP
  filter_upwards [hv,hl.eventually (eventually_gt_atTop (C+l₀))] with i hi hii
  let _ : Fact (l i).Prime := ⟨hi.1⟩
  obtain ⟨P,H,_,hc⟩ := hpack (l i) (by omega) (v i) hi.2.1
  have he := hl₀ (l i) (by omega) (v i).val hi.2.1
  have hbit := hc.meter (two_mem two_adic_irreducible) hπ₀ ht he hi.2.2 hη₀ hζ₀ hd₀ hoB heB
  refine ⟨inferInstance,hi.2.1,P,H,hc,hbit.1,?_⟩
  intro θ η π ζ hθ hη hζ hd hπ
  exact (hc.meter (two_mem two_adic_irreducible) hπ ht he hi.2.2 hη hζ hd hoB
    (hB hθ hη hζ hd hπ).2).2.1

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray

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
def Balanced (s : Sample k ε m) [Fact d.Prime] (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ)
    (H:(cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)→(ℕ→ℕ)→(ℕ→cutGroup χ)→ℕ→Prop) : Prop :=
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
       ∀ x:Old (product S) → K.fixingSubgroup, (∀ q, AbsoluteFrob q.val (x q).val) →
         H ψ p v' (4*∑ q, 2^(θ (x q)).toAdd.valuation)) ∧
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


end ReciprocalSums.DescentCohomology.Stage

namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Velu CM.Return.Landing CM.QSeries CM.QSeries.Quay
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {k N p q T : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

open ReciprocalSums.OnePlace Filter

def Evened (s:Sample k ε m) (N:ℕ) [NeZero N] (δ:ℚ) (M:Model)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ ιc:AA→+*ℂ, ∀ (T q:ℕ) [Fact q.Prime],q≠2 → q.Coprime N →
  ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (_:CompanionData (T+q+4*N) m p χ)
    (hχ:Cuts (-(p:ℚ)) χ),
    let := cut_number_field hχ
    let := quadratic_order (cut_degree hχ)
    7<p ∧ ReciprocalSums.CMCharacters.Selected p (tame N) ∧ (∀ r∈tame N,r<p ∧ r∣p+1) ∧ CutMatrix s hχ (tame N) ∧
    StrictFamily m hχ (tame N) ∧
    ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ AxisPair.Ray.Realized χ m M X ιc ∧
      ReciprocalSums.DescentCohomology.Stage.Balanced s hχ (tame N)
        (fun ψ l v j => AxisPair.Ray.Metered χ m δ ψ l v j X M ιc V c)

set_option maxHeartbeats 3800000 in
theorem Tuned.evened [NeZero N] {s:Sample k ε m} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} (h:Tuned s N δ M V c) : Evened s N δ M V c := by
  obtain ⟨ιc,h⟩ := h
  refine ⟨ιc,?_⟩
  intro T q hq hq' hn
  obtain ⟨p,hp,χ,hP,hχ,h7,hsel,hB,hC,hF,hR,X,ha,hr,hread⟩ := h T q hq' hn
  let _ := cut_number_field hχ
  let _ := quadratic_order (cut_degree hχ)
  have ho : p%8=7 := by have := hP.2.1; omega
  have hu := (cut_arithmetic hp.out ho hχ).2
  have hsq : IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) := by
    rw [map_neg,map_natCast]
    exact hP.2.2.2.1 2 (by have := hq.out.two_le; have := NeZero.pos N; omega)
  obtain ⟨b,hb⟩ := X.marked hu
  obtain ⟨hf,θ,u,ρ,δ',ω,α,l,g,τ,v,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn',
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,H⟩ := hR
  have hsplit : ∀ᶠ i in atTop,(l i).Prime ∧ AbsoluteFrob (l i) (v' i).val ∧
      shave 3 (ψ (v' i))=Multiplicative.ofAdd 4 := by
    filter_upwards [hv,hnext] with i hvi ni
    rw [←hmatch (v i) (v' i) (hv' i).symm,hv' i,hvi]
    exact ⟨(hl i).1,(hl i).2.2,ni⟩
  have hNew := (hread ψ l v' hgauge).metered s ho hu hχ hsq hb hpr hsplit
  refine ⟨p,hp,χ,hP,hχ,h7,hsel,hB,hC,hF,X,ha,hr,hf,θ,u,ρ,δ',ω,α,l,g,τ,v,
    hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn',hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,
    ⟨ψ,v',hψ,hv',hmatch,?_⟩,H⟩
  intro x hx
  have htally := ReciprocalSums.DescentCohomology.Stage.marked_tally hχ hP.2.1 hsel hu hb hψ hmatch x hx
  rw [htally] at hNew
  exact hNew

def EvenedFamily (s:Sample k ε m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) : Prop :=
  ∃ d:ℕ, 0<d ∧ 2∣d ∧ supports m d ∧ ∀ r:ℕ, 0<r → d∣r →
    ∃ (hN:1<r^2) (δ:ℚ) (M:Model),
      letI : NeZero (r^2) := ⟨(lt_trans Nat.zero_lt_one hN).ne'⟩
      δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match D M m δ (r^2) ∧
        Param M m hN 0 (periodMap D he) ((δ:ℂ)/D.r) ∧
          Evened s (r^2) δ M (periodMap D he) ((δ:ℂ)/D.r)

theorem TunedFamily.evened {s:Sample k ε m} {D:Mark L α β}
    {he:WP.lam L α β=(m:ℂ)} (h:TunedFamily s D he) : EvenedFamily s D he := by
  obtain ⟨d,h₁,h₂,h₃,h⟩ := h
  refine ⟨d,h₁,h₂,h₃,?_⟩
  intro r hr hd
  obtain ⟨hN,δ,M,hδ,hb,hc,hp,hh⟩ := h r hr hd
  let _ : NeZero (r^2) := ⟨by positivity⟩
  exact ⟨hN,δ,M,hδ,hb,hc,hp,hh.evened⟩

theorem evened_route (s:Sample k ε m) :
    ∃ d X Y T U V:ℕ, ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (P:PeriodPair) (a b:ℂ) (D:Mark P a b) (he:WP.lam P a b=(m:ℂ)),
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧
        ((HasMap (curve d X Y U V) ∨ Weak (curve d X Y U V)) → EvenedFamily s D he) := by
  obtain ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,h⟩ := tuned_route s
  exact ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,fun H=>(h H).evened⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
