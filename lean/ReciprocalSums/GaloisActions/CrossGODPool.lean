import ReciprocalSums.Cohomology.CrossMLineage
import ReciprocalSums.Cohomology.CrossMRowPress
/-! Simultaneous realizability without intersecting infinitely many
ultrafilter-large sets. Each normalized global representative contributes
to the SAME set of eligible generators; span closure is applied only
after taking the submodule of realizable rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.DescentCohomology.Braid (Motion roll Reflects)
open Triad.Braid
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "A₂" => PadicAlgCl 2
variable {χ:Quad ℚ} {I E R W:Type} [Fintype E] [CommRing R] [Algebra O R]
    [CommRing W] [Algebra O W]
    {J:I→Type} [∀i,AddCommGroup (J i)] [∀i,Fintype (J i)]
    {α β:ℚ} {U:Axes (Geom α β)} (M:Dial E R)
    {u:Ultrafilter I} {a:I→ℕ} {A:∀i,J i→R} {b:∀i,Γ ℚ→J i}
    {q:I→ℕ} {ζ:A₂} {l:(I→cutGroup χ)→R} {h:I→cutGroup χ} {t:R}

/-- A finite stage retains the actual positions, their witnesses of
division and the correction giving the descended row. -/
def Eligible {G:Type} [AddCommGroup G] [Fintype G]
    (χ:Quad ℚ) (A:G→R) (T:R→+*W) (b:GI→G) (q:ℕ) (ζ:A₂)
    (e:ℕ) (old:Finset ℕ) : Set (cutGroup χ→W→+Geom α β) :=
  {z | ∃ (P Q:G→Geom α β) (Z:GI→G→Geom α β) (c:R) (X:GI→W→+Geom α β),
    TwistedDescent χ (-b) e P Q Z ∧ StableSheet χ P ζ ∧
    (∀p:ℕ,∀[Fact p.Prime],p≠2→p≠q→p∉old→OddDeck.Fixed χ p P) ∧
    Weave.Thread (cutGroup χ) (T ∘ A) b e X ∧
    Measured χ M A T b e c Z X ∧ (∀g:cutGroup χ,X g.val=z g)}

theorem eligible_cap {G:Type} [AddCommGroup G] [Fintype G]
    {A:G→R} {T:R→+*W} {b:GI→G} {q e:ℕ} {old:Finset ℕ}
    {z:cutGroup χ→W→+Geom α β} (hz:z∈Eligible M χ A T b q ζ e old) :
    ∀g v,(2:ℕ)^e • z g v=0:=by
  obtain ⟨P,Q,Z,c,X,_,_,_,hx,_,h⟩:=hz
  intro g v
  rw [←h g]
  exact hx.apt _ g.property v

/-- Use existential witnesses at each fibre. No countability assumption
on the normalized CM histories or their span is made. -/
theorem cm_meets {r s e:ℕ} {τ:GI} {old:I→Finset ℕ}
    (T:R→+*W) (ht:Function.Surjective T)
    (hker:∀x,T x=0 ↔ t^s∣x) (hrs:r ≤ s)
    (d:Base α β U χ τ) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Triad.Shore.Near u (fun i=>A i (b i (x i).val)) (l x))
    (hh:l h= -1)
    (hL:∀ᶠ i in (u:Filter I),Loc (fun x:cutGroup χ=>A i (b i x.val)) ∧
      ∀x y:cutGroup χ,(2:R)^a i ∣ A i (b i (x*y).val)-A i (b i x.val)*A i (b i y.val))
    (hb:∀ᶠ i in (u:Filter I),Motion (cutGroup χ) (b i))
    (S:I→Set (cutGroup χ→W→+Geom α β)) :
    cmSpace U M u a A b q ζ l h t r old ≤
      Meets U u T e (fun i=>AddSubmonoid.closure
        (S i ∪ Eligible M χ (A i) T (b i) (q i) ζ e (old i))) := by
  apply Submodule.span_le.mpr
  rintro f ⟨Z,z,H,hf⟩
  have hk:∀x:I→cutGroup χ,∀v:R,
      orientAt U u h (register U u a z) (x,t^s*v)=0:=by
    intro x v
    obtain ⟨c,hc⟩:=pow_dvd_pow t hrs
    rw [hc,mul_assoc]
    exact H.killed x (c*v)
  refine H.tracks.translates_meet ha hl hL M.b T ht (t^s) hker h hh hk e _ ?_ hf
  let δ:O:=(ReciprocalSums.EllipticCurves.TateImage.limit u (overCut U χ) h + 1).det
  let w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:=rebate U u h _ (H.tracks.inside ha hl) 1
  filter_upwards [H.actual,hb,ha.eventually (eventually_ge_atTop e)] with i hi hbi hei
  obtain ⟨P,Q,hz,heq,hstable,hold⟩:=hi
  intro v hv hv' x
  obtain ⟨x',rfl⟩:=ht x
  rw [heq] at hv'
  obtain ⟨Z',hd,hm⟩:=Measured.of_press (M:=M) (a:=A i) (T:=T) (δ:=δ) (v:=v)
    (w:=(Triad.Shore.slot U e).comp w) d hbi hz hei (fun _=>Triad.Shore.slot_tors U e _) hv'
  have hline:Weave.Thread (cutGroup χ) (T ∘ A i) (b i) e (spread v):=expand_line hv
  apply AddSubmonoid.subset_closure
  refine Or.inr ⟨P,_,Z',_,_,hd,hstable,hold,hline.translated (T x'),hm.translated x',?_⟩
  intro g
  apply AddMonoidHom.ext
  intro t'
  rw [Weave.shiftBy_at,spread_val v g.val g.property]
  rfl

end ReciprocalSums.CrossPrime.Triad.Shore
end
