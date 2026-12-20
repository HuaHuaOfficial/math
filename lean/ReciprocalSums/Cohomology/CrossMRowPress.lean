import ReciprocalSums.Cohomology.CrossMLoomFixed
import ReciprocalSums.Cohomology.CrossMRise
import ReciprocalSums.GaloisActions.CrossGSurvey
import ReciprocalSums.DescentConditions.CrossDWeft
import ReciprocalSums.PrincipalSeries.Rise

/-! At one finite precision the descended row is simultaneously tested
at every address of the new inertial element and the previous list of
Frobenius squares. The row is the very one obtained by subtracting the
fixed local correction, not a fresh choice of residue or axis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Braid (vanish_difference)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+ReciprocalSums.CrossPrime.Triad.Geom α β}
variable {e:ℕ} {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}
variable {W:Type} [CommRing W]

theorem Tracks.press (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hL:∀ᶠ i in (u:Filter I),Loc (L i) ∧
      ∀x y,(2:R)^a i ∣ L i (x*y)-L i x*L i y)
    (B:Module.Basis J O R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:R,
      orientAt U u h (register U u a g) (x,c*t)=0)
    (S:Finset (I→cutGroup χ))
    (hz:∀x∈S,∀t:R,orientAt U u h (register U u a g) (x,t)=0)
    (σ:I→cutGroup χ) (e:ℕ) :
    let δ:O:=(TateImage.limit u (ReciprocalSums.CrossPrime.Triad.overCut U χ) h + 1).det
    let w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:=rebate U u h _ (tr.inside ha hl) 1
    ∀ᶠ i in (u:Filter I),∃v:cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β,
      FiniteLine e (P ∘ L i) v ∧
      (∀x t,v x (P t)=(2:ℕ)^(a i-e) • g i x (δ • t) -
        (move α β x (slot U e (w (L i x*t))) - slot U e (w t))) ∧
      (∀x∈S,∀t:W,v (x i) t=0) ∧
      (∀t:R,v (σ i) (P t)=slot U e (orientAt U u h (register U u a g) (σ,t))) := by
  intro δ w
  let F:=orientAt U u h (register U u a g)
  let Z:=fun i=>fixedRow e (a i) δ ((slot U e).comp w) (L i) (g i)
  have hr:=tr.descent ha hl hL B P hs c hk h hh h₀ e
  have hp:Proxy U u e F Z:=tr.proxy_orient ha hl h hh e
  have hcap:∀ᶠ i in (u:Filter I),∀x t,(2:ℕ)^e • Z i x t=0:=by
    filter_upwards [hr] with i hi
    obtain ⟨v,hv,he⟩:=hi
    intro x t
    rw [show Z i x t=v x (P t) from (fixedRow_value e (a i) δ ((slot U e).comp w) (L i) (g i) x t).trans (he x t).symm]
    exact hv.cap _ _
  have hlin:= (orientAt_inside (tr.inside (U:=U) ha hl) h hh).1
  filter_upwards [hr,hp.old hcap B S hz,hp.columns hlin hcap B σ] with i hi ho ht
  obtain ⟨v,hv,he⟩:=hi
  have he' (x:cutGroup χ) (t:R) : v x (P t)=Z i x t:=
    (he x t).trans (fixedRow_value e (a i) δ ((slot U e).comp w) (L i) (g i) x t).symm
  refine ⟨v,hv,he,?_,fun t=>(he' _ _).trans (ht t).symm⟩
  intro x hx t
  obtain ⟨t,rfl⟩:=hs t
  exact (he' _ _).trans (ho _ hx _)

/-- Every translate of this one corrected row lies in the very same module
of finite proxies, not only in a separately chosen local model.
The finite submonoid may include additional strict classes. -/
theorem Tracks.translates_meet (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hL:∀ᶠ i in (u:Filter I),Loc (L i) ∧
      ∀x y,(2:R)^a i ∣ L i (x*y)-L i x*L i y)
    (B:Module.Basis J O R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:R,
      orientAt U u h (register U u a g) (x,c*t)=0)
    (e:ℕ) (A:I→AddSubmonoid (cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β)) :
    let δ:O:=(TateImage.limit u (ReciprocalSums.CrossPrime.Triad.overCut U χ) h + 1).det
    let w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:=rebate U u h _ (tr.inside ha hl) 1
    (∀ᶠ i in (u:Filter I),∀v:cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β,
      FiniteLine e (P ∘ L i) v →
      (∀x t,v x (P t)=(2:ℕ)^(a i-e) • g i x (δ • t) -
        (move α β x (slot U e (w (L i x*t))) - slot U e (w t))) →
      ∀d:W,(fun x=>(v x).comp (AddMonoidHom.mulLeft d))∈A i) →
    LinearMap.range (translates (orientAt_inside (tr.inside (U:=U) ha hl) h hh)) ≤
      Meets U u P e A := by
  intro δ w hA
  let good (i:I) (v:cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β):=FiniteLine e (P ∘ L i) v ∧
    ∀x t,v x (P t)=(2:ℕ)^(a i-e) • g i x (δ • t) -
        (move α β x (slot U e (w (L i x*t))) - slot U e (w t))
  let v (i:I):cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β:=if hi:∃y,good i y then hi.choose else 0
  have hv:∀ᶠ i in (u:Filter I),good i (v i):=by
    filter_upwards [tr.descent ha hl hL B P hs c hk h hh h₀ e] with i hi
    have he:∃y,good i y:=hi
    unfold v
    rw [dite_eq_left he]
    exact he.choose_spec
  rintro _ ⟨d,rfl⟩
  refine ⟨fun i x=>(v i x).comp (AddMonoidHom.mulLeft (P d)),?_,?_⟩
  · intro x t
    have hpr:=tr.proxy_orient (U:=U) ha hl h hh e
    filter_upwards [hv,hpr x (d*t)] with i hi ht
    change slot U e (orientAt U u h (register U u a g) (x,d*t))=v i (x i) (P d * P t)
    rw [←map_mul,hi.2]
    exact ht.trans (fixedRow_value e (a i) δ ((slot U e).comp w) (L i) (g i) (x i) (d*t))
  filter_upwards [hv,hA] with i hi hA'
  exact hA' _ hi.1 hi.2 _

/- A strict row observed in the original thin quotient also gives a
proxy at every larger quotient. The equality is imposed on the maps
themselves, never by matching the dimensions of their domains. -/
open ReciprocalSums.CrossPrime.Triad.Weave (reduceRow weft)

theorem strict_meets {n:ℕ} {p:Polynomial (Store n)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (ι:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β))
    {F:cutField χ→+*ℚ_[2]} {s v:I→Γ (cutField χ)→ℕ}
    {N:I→Set (Γ (cutField χ))} {X:I→ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) p}
    (ha:Tendsto a (u:Filter I) atTop)
    (hX:∀ᶠi in (u:Filter I),ReciprocalSums.CrossPrime.Triad.Radial.Strict (α:cutField χ) (β:cutField χ) (s i) (v i) (N i) F p (a i) (X i))
    (P:R→+*W) (Q:W→+*AdjoinRoot p) (D:R→+*AdjoinRoot p)
    (hD:∀t:R,Q (P t)=D t) (e:ℕ) (B:I→AddSubmonoid (cutGroup χ→W→+ReciprocalSums.CrossPrime.Triad.Geom α β))
    (hB:∀ᶠi in (u:Filter I),
      (fun x:cutGroup χ=>reduceRow Q (weft A ι α β ((2:ℕ)^(a i-e) • X i)) x.val)∈B i):
    ReciprocalSums.DescentCohomology.Shore.inflateRow D (reading A ι U u a X)∈Meets U u P e B := by
  refine ⟨fun i x=>reduceRow Q (weft A ι α β ((2:ℕ)^(a i-e) • X i)) x.val,?_,hB⟩
  intro x t
  have hz:∀ᶠi in (u:Filter I),(2:ℕ)^(a i) • exportRow A ι α β (X i) (x i) (D t)=0:=
    hX.mono fun i hi=>export_tors A ι hi (x i) (D t)
  filter_upwards [residue_event U ha hz e] with i hi
  change slot U e (reading A ι U u a X (x,D t))=
    abroad ι α β (((2:ℕ)^(a i-e) • X i) (A.pull (x i).val) (Q (P t)))
  rw [hD,Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul]
  exact hi

theorem lens_tower {n r s k:ℕ} {p:ArithmeticFiber n} (X:Lens p)
    (hr : r ≤ s) (hs : s ≤ k) (t:X.space k) :
    X.fall hr (X.fall hs t)=X.fall (hr.trans hs) t:=by
  obtain ⟨v,rfl⟩:=AdjoinRoot.mk_surjective t
  rfl


end ReciprocalSums.CrossPrime.Triad.Shore
end
