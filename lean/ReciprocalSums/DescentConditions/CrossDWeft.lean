import ReciprocalSums.DescentConditions.CrossDWeaver
import ReciprocalSums.GaloisActions.CrossGSite
import ReciprocalSums.PrimeSelection.CrossPAbroad
import ReciprocalSums.Descent.LocalBack

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.WeilPairing (twistedMap Symbols)
open ReciprocalSums.WeilPairing.Descent (Split Cycle Core actU)
open ReciprocalSums.EllipticCurves (Site atSite placeMap place_ne_zero)
open ReciprocalSums.EllipticCurves.Tower (twistedRes Loc)
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass (localValue OddZero one_branch)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Center Filter Finset
open ReciprocalSums.DescentCohomology.Braid (Motion)
open scoped Classical Topology
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement
open ReciprocalSums.DescentCohomology.Radial (phase)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Anchor Aligned align)
open ReciprocalSums.Frobenius (AA)
open Radial (Tape Strict)
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {ma mb d:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (ma:cutField χ) (mb:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {P D:I→Geom ma mb} {u t:G₂→I}
    {F:cutField χ→+*k₂}
    {J:Type} [Fintype J] (M:Dial J (AdjoinRoot p))

def weft (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (ma mb:ℚ)
    (X:Tape (ma:cutField χ) (mb:cutField χ) p) (g:Γ ℚ):AdjoinRoot p→+Geom ma mb :=
  (abroad i ma mb).comp (X (A.pull g))

theorem weft_at (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (ma mb:ℚ)
    (X:Tape (ma:cutField χ) (mb:cutField χ) p) (g:Γ ℚ) (x:AdjoinRoot p):
    weft A i ma mb X g x=abroad i ma mb (X (A.pull g) x):=rfl

theorem weft_thread (he:ReciprocalSums.RayClassGroups.Intertwines i ρ)
    (hx:Strict (ma:cutField χ) (mb:cutField χ) s v B F₂ p e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)):
    Thread (cutGroup χ) a b e (weft A i ma mb X):=by
  refine ⟨fun g _ x=>?_,fun x g=>?_,fun g hg f hf=>?_⟩
  · rw [weft_at,←map_nsmul,hx.capped,map_zero]
  · exact (A.cont.continuousAt.eventually (hx.continuousAt x (A.pull g))).mono
      fun y hy=>congrArg (abroad i ma mb) hy
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.add_apply,step_at,weft_at,weft_at,weft_at,
    A.mul g hg f hf,hx.rule,map_add,abroad_act he,A.on_cut g hg,hw g hg]

theorem weft_place (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F a₀)
    (hx:Strict (ma:cutField χ) (mb:cutField χ) s v B F₂ p e X) (g:G₂) (x:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (weft A i ma mb X) g x=(hx.atSite F g x).val:=by
  change Triad.place ma mb dyad a₀⁻¹
    (abroad i ma mb (X (A.pull (twistedRes dyad a₀⁻¹ g)) x))=
      Bank.convertAt ma mb F (X (resGal F g) x)
  rw [ha.at_return A he g,←branch_place]
  exact (Bank.aligned_branch ha (abroad i ma mb (X (resGal F g) x))).trans
    (congrArg (Bank.convertAt ma mb F)
      (here_abroad (i:=i) (α:=ma) (β:=mb) (X (resGal F g) x)))

theorem weft_zero (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₂ a₀)
    (hx:Strict (ma:cutField χ) (mb:cutField χ) s v B F₂ p e X) (g:G₂) (x:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (weft A i ma mb X) g x=0:=by
  rw [weft_place A he ha hx,hx.atSite_strict]
  rfl

theorem strict_connect
    (hd:d<0) (hχ:Cuts d χ) (hα:ma≠0) (hm:mb≠0) (hl:ma≠mb)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂)
    (hv:Wave e a) (hx:Strict (ma:cutField χ) (mb:cutField χ) s v B F₂ p e X)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    {Y:Γ ℚ→AdjoinRoot p→+Geom ma mb}
    (hy:Thread (cutGroup χ) a (-b) e Y)
    (hod:OddZero χ (2^e) (cup M hα hm hl e a b (weft A i ma mb X) Y))
    (Y₀:G₂→Duo.Tangent (AdjoinRoot p) (ma:k₂) (mb:k₂) e)
    (hY:∀g x,restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val):
    neutral e ((Duo.Dial.pair M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) hv hu ht ho).cup
      (hx.atSite F₁) Y₀):=by
  obtain ⟨z,hz⟩:=align i F₂
  have hn:χ a₀⁻¹≠χ z⁻¹:=by rw [map_inv,map_inv,Ne,inv_inj];exact ha.sign hz hF
  have hi (g:G₂):twistedRes dyad z⁻¹ g∈cutGroup χ:=by
    change z⁻¹*resGal (Rat.castHom k₂) g*(z⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact hz.inside he g
  exact connect M hα hm hl hd hχ hi hn hv hb (weft_thread A he hx hw)
    hy hod (weft_zero A he hz hx) hu ht ho hr (hx.atSite F₁) Y₀ (weft_place A he ha hx) hY

end ReciprocalSums.CrossPrime.Triad.Weave
end
