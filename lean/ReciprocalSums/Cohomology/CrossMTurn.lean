import ReciprocalSums.ModularForms.CrossHLower
import ReciprocalSums.ModularForms.CrossHAttach
import ReciprocalSums.Cohomology.CrossMSteady
import ReciprocalSums.Cohomology.CrossMGerm
import ReciprocalSums.Cohomology.CrossMFall
import ReciprocalSums.PrincipalSeries.Turn

/-! The opposite row along a common ultralimit and an integral tape. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad
namespace Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.CrossPrime.Triad.Braid (Dossier ChargedLift)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "DX" => ℕ×ℕ

variable {χ:Quad ℚ} {J R W:Type} [Fintype J] [CommRing R] [Algebra O R]
  [CommRing W] [Algebra O W] {u:Ultrafilter ℕ} {α β:ℚ} {U:Axes (Geom α β)}
  {r:ℕ→ℕ} {lam0:(DX→cutGroup χ)→R} {L:ℕ→cutGroup χ→R}
  {g:DX→cutGroup χ→R→+Geom α β} {b e:ℕ} {a₀ b₀ b₂:GI}
  {H:ℕ→Type} [∀i,AddCommGroup (H i)] [∀i,Fintype (H i)]

theorem Tracks.reaches (tr:Tracks (twin r u) (fun j=>j.1+1) (L ∘ Prod.snd) g)
    (hlong:Tendsto r (u:Filter ℕ) atTop)
    (hl:∀x:DX→cutGroup χ,Near (twin r u) (fun i:DX=>L i.2 (x i)) (lam0 x))
    (hL:∀ᶠ i in (twin r u:Filter DX),Loc (L i.2) ∧
      ∀x y,(2:R)^(i.1+1) ∣ L i.2 (x*y)-L i.2 x*L i.2 y)
    (M:Dial J R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:DX→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:DX→cutGroup χ,∀t:R,
      orientAt U (twin r u) h (register U (twin r u) (fun j=>j.1+1) g) (x,c*t)=0)
    (a:∀i,H i→R) (a':∀i,H i→W) (β₁:∀i,GI→H i)
    (B:∀i,H i→Geom (α:k₂) (β:k₂))
    (hP:∀i j,P (a i j)=a' i j) (hb:χ b₀=χ a₀) (hc:χ a₀≠χ b₂)
    (hβ₁:∀ᶠ i in (u:Filter ℕ), Motion (cutGroup χ) (β₁ i) ∧ Reflects χ (β₁ i) ∧
      ∀x:cutGroup χ,L i x = a i (β₁ i x.val))
    (hd:∀ᶠ i in (twin r u:Filter DX),
      Dossier χ M (a i.2) (β₁ i.2) (i.1+1) b₀ b₂ (B i.2) (g i)) :
    let δ:O:=(TateImage.limit (twin r u) (overCut U χ) h + 1).det
    ∀C e:ℕ,∀ᶠ i in (u:Filter ℕ),∃P' D:H i→Geom α β,
      (∀j,(2:ℕ)^e • D j=P' j) ∧
      (∀x∈cutGroup χ,∀j,G5.CTSk.act (stable α β) x (P' j)=P' (j+β₁ i x)) ∧ B i=branchAt α β b₀ ∘ P' ∧
      ∃Y:GI→W→+Geom α β,Weave.Thread (cutGroup χ) (a' i) (-(β₁ i)) e Y ∧
        ChargedLift χ M (a i) P (β₁ i) e C D a₀ b₀ (algebraMap O R δ) Y := by
  intro δ C e
  have ha:Tendsto (fun j:DX=>j.1+1) (twin r u:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hlong)
  let w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:=rebate U (twin r u) h _ (tr.inside ha hl) 1
  have hw:=tr.descent ha hl hL M.b P hs c hk h hh h₀ e
  obtain ⟨j,hj⟩:=((twin_iff r u _).mp
    (((ha.eventually (eventually_ge_atTop e)).and hw).and hd)).exists
  filter_upwards [hβ₁,hj] with i hi hi'
  rcases hi' with ⟨⟨ej,v,hv,hv'⟩,hgi⟩
  have hlo:=hgi.lower hi.1 hi.2.1 (fun h=>hc (hb.symm.trans h)) ej
  exact hlo.brings hi.1 hi.2.1 hb hc (hP i) C δ hi.2.2 ((slot U e).comp w)
    (fun t=>slot_tors U e _) hv hv'


end Shore
end ReciprocalSums.CrossPrime.Triad

end
