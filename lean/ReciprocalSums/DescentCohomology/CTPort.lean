import ReciprocalSums.DescentCohomology.CTCollect

/-!
# The signed sheet and the same actual companion
The lower bound is paid once, before choosing the companion. The same
choice of place, clock and inverse-system generator then works at every
later fixed width and Kummer accuracy.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

def Port {K N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {m ε:ℚ} {χ:Quad ℚ} (sm:Sample K ε m) (δ:ℚ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ→ℕ) (γ:ℕ→cutGroup χ) (d:ℕ)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ) : Prop :=
  ∃ (_:∀i,Fact (r i).Prime) (π₀:(𝓞 W)→+*ZMod N), Reverse X.o X.πN π₀ ∧
  ∃ (σ:ℂ→+*K₂) (G:Geom m→+K₂), (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧
  ∃ (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Ray.Mounted θ d X J ιc z G u D ∧
  ∃ (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (m:K₂)→+K₂),
    emb b₀=σ.comp ιc ∧ cyclo 2 g₀ ∧ Compatible g₀ v ∧ NormalLog (m:=m) Z ∧
  ∃ (τ:Γ ℚ), (J_matrix sm τ).trace≠2 ∧
    Tendsto (fun i=>J_matrix sm (γ i).val) atTop (𝓝 (J_matrix sm τ)) ∧
      let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
      ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (Q:Points m) (g:Tate ((ordinary m).HSel χ)),
        ReciprocalSums.Selmer.base m Q=oldTrace π₀ X.o X.R (read ιc J m) ∧
        (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m Q) g ∧
        ∀ᶠ n:ℕ in atTop, ∀ j t:ℕ, admissible N (n+1+2)→∀ᶠ i in atTop,
        Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=X.R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At sm.gates.1.ne' X.o π₀ ιc R' P sm.gates.2.1.ne J 1 j L a ψ
              ((((1:O)*((J_matrix sm τ).trace-2)) • g)
                (dyadicModuleEquiv (denominator j))) ∧
            (centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 =
              (((pointTrace m (r i)-2:ℤ):K₂)*G (oldTrace π₀ X.o X.R (read ιc J m)))^2) ∧
            ∃ (c:I h→O) (F:Sheet O), Taken m δ hs b₀ g₀ v Z (n+1) t d X π₀ ιc J R' P L a ψ u z G D c F

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse

namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Velu CM.Return.Landing CM.QSeries CM.QSeries.Quay
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {k N p q T : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

open ReciprocalSums.OnePlace Filter

def Landed (s:Sample k ε m) (N:ℕ) [NeZero N] (δ:ℚ) (M:Model)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ ιc:AA→+*ℂ, ∃ B:ℕ, ∀ (T q:ℕ) [Fact q.Prime],B≤T → q≠2 → q.Coprime N →
  ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (_:CompanionData (T+q+4*N) m p χ)
    (hχ:Cuts (-(p:ℚ)) χ),
    let := cut_number_field hχ
    let := quadratic_order (cut_degree hχ)
    7<p ∧ ReciprocalSums.CMCharacters.Selected p (tame N) ∧ (∀ r∈tame N,r<p ∧ r∣p+1) ∧ CutMatrix s hχ (tame N) ∧
    StrictFamily m hχ (tame N) ∧
    ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ AxisPair.Ray.Realized χ m M X ιc ∧
      ReciprocalSums.DescentCohomology.Stage.Balanced s hχ (tame N)
        (fun ψ l v j => AxisPair.Ray.Metered χ m δ ψ l v j X M ιc V c ∧
          AxisPair.Pulse.Port s δ ψ l v j X M ιc)

open ReciprocalSums.TateModule (J_matrix)
open ReciprocalSums.DescentCohomology.LocalTwo.Unram
open scoped Topology

theorem Evened.landed [NeZero N] {s:Sample k ε m} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} (h:Evened s N δ M V c)
    (hN:1<N) (hdiv:4∣N) (support:supports m N) (E:Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (hm:Match E M m δ N) : Landed s N δ M V c := by
  obtain ⟨ιc,h⟩:=h
  obtain ⟨B,hB⟩:=AxisPair.Pulse.collected s hN hdiv support E he hd hδ hm
  refine ⟨ιc,B,?_⟩
  intro T q hq hT hq' hn
  obtain ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hC,hF,X,ha,hr,hR⟩:=h T q hq' hn
  let _ := cut_number_field hχ
  let _ := quadratic_order (cut_degree hχ)
  have ho : p%8=7 := by have := hP.2.1; omega
  have hu := (cut_arithmetic hp.out ho hχ).2
  obtain ⟨b,hmark⟩ := X.marked hu
  have hfans:AxisPair.Fans X.πN:=by
    intro r hr
    obtain ⟨h,P,hP,_⟩:=hmark r hr
    exact ⟨h,P,hP⟩
  obtain ⟨hf,θ,u,ρ,δ',ω,α,l,g,τ,v,hθ,hE,hρ,hbij,hδ',hw,hα,hN',hdeg,hpr,hn',
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,H⟩ := hR
  refine ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hC,hF,X,ha,hr,hf,θ,u,ρ,δ',ω,α,l,g,τ,v,
    hθ,hE,hρ,hbij,hδ',hw,hα,hN',hdeg,hpr,hn',hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,
    ⟨ψ,v',hψ,hv',hmatch,?_⟩,H⟩
  intro x hx
  have HH:=hgauge x hx
  refine ⟨HH,?_⟩
  obtain ⟨π₀,hπ⟩:=AxisPair.Facing.make X.o X.πN
  obtain ⟨σ,hσ,G,hG,z,u',D,hM⟩:=HH.mounted X.even
  obtain ⟨b₀,hem⟩:=actual_place (σ.comp ιc)
  obtain ⟨g₀,hg₀,_⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.actual s
  obtain ⟨w,hw'⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.tower hg₀
  obtain ⟨Z,hZ⟩:=Tube.extend (Tube.sample_bound s)
  have eg:∀ᶠ i in atTop,(v' i).val=g i :=
    hv.mono fun i hi=>(hv' i).trans hi
  have hvJ : Tendsto (fun i=>J_matrix s (v' i).val) atTop (𝓝 (J_matrix s τ.val)) :=
    hJ.congr' (eg.mono fun _ hi=>congrArg (J_matrix s) hi.symm)
  letI : ∀i,Fact (l i).Prime:=fun i=>⟨(hl i).1⟩
  refine ⟨inferInstance,π₀,hπ,σ,G,hσ,hG,z,u',D,hM,b₀,g₀,w,Z,hem,hg₀,hw',hZ,τ.val,htr,hvJ,?_⟩
  have hlarge:B<p:=by have := hP.1;omega
  obtain ⟨τ₀,hτ₀⟩:=hP.2.2.2.2.2.1
  exact hB (X:=X) (γ:=v') (r:=l) hlarge hP.2.2.1 hτ₀ hπ ho hχ hσ hG
    hfans hu X.odd hψ.1 hM hem hg₀ hw' hZ hpr hn'
    (eg.mono fun i hi=>by rw [hi]; exact (hl i).2.2) hvJ ht
    (hnext.mono fun i hi=>by rw [←hmatch (v i) (v' i) (hv' i).symm];exact hi)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
