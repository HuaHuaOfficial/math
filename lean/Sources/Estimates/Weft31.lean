import DotsRowWeave

/- The genuine global strict row is a hom on the coefficient algebra
   itself; it is not reselected for each basis position. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
namespace DotsCT.Weave
open AstraSelmer DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary DotsCurve.Tower.Binary.Port DotsCurve.Tower.Binary.Duo
open DotsCurve.Tower.Binary.Compass
open DotsCT.Pass DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo
open AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {m d:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (m:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {P D:I→Geom m} {u t:G₂→I}
    {F:cutField χ→+*k₂}
    {J:Type} [Fintype J] (M:Dial J (AdjoinRoot p))

def weft (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ)
    (X:Tape (m:cutField χ) p) (g:Γ ℚ):AdjoinRoot p→+Geom m :=
  (abroad i m).comp (X (A.pull g))

theorem weft_at (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ)
    (X:Tape (m:cutField χ) p) (g:Γ ℚ) (x:AdjoinRoot p):
    weft A i m X g x=abroad i m (X (A.pull g) x):=rfl

theorem weft_thread (he:AstraRay.Intertwines i ρ)
    (hx:Strict (m:cutField χ) s v B F₂ p e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)):
    Thread (cutGroup χ) a b e (weft A i m X):=by
  refine ⟨fun g _ x=>?_,fun x g=>?_,fun g hg f hf=>?_⟩
  · rw [weft_at,←map_nsmul,hx.capped,map_zero]
  · exact (A.cont.continuousAt.eventually (hx.continuousAt x (A.pull g))).mono
      fun y hy=>congrArg (abroad i m) hy
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.add_apply,step_at,weft_at,weft_at,weft_at,
    A.mul g hg f hf,hx.rule,map_add,abroad_act he,A.on_cut g hg,hw g hg]

theorem weft_place (he:AstraRay.Intertwines i ρ) (ha:Aligned i F a₀)
    (hx:Strict (m:cutField χ) s v B F₂ p e X) (g:G₂) (x:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (weft A i m X) g x=(hx.atSite F g x).val:=by
  change mapGeom (Rat.castHom k₂) m (act m (a₀⁻¹)⁻¹ (abroad i m
    (X (A.pull (twistedRes dyad a₀⁻¹ g)) x)))=DotsCT.Bank.place m F (X (resGal F g) x)
  rw [ha.at_return A he g,inv_inv]
  change branchAt m a₀ (abroad i m (X (resGal F g) x)) = _
  rw [ha.point,here_abroad]

theorem weft_zero (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₂ a₀)
    (hx:Strict (m:cutField χ) s v B F₂ p e X) (g:G₂) (x:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (weft A i m X) g x=0:=by
  rw [weft_place A he ha hx,hx.atSite_strict]
  rfl

theorem strict_connect
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂)
    (hv:Wave e a) (hx:Strict (m:cutField χ) s v B F₂ p e X)
    (hb:Braid.Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    {Y:Γ ℚ→AdjoinRoot p→+Geom m}
    (hy:Thread (cutGroup χ) a (-b) e Y)
    (hod:OddZero χ (2^e) (cup M hm hl e a b (weft A i m X) Y))
    (Y₀:G₂→Tangent (AdjoinRoot p) (m:k₂) e)
    (hY:∀g x,restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val):
    neutral e ((M.pair (place_ne_zero dyad hm) (place_ne_one dyad hl) hv hu ht ho).cup
      (hx.atSite F₁) Y₀):=by
  obtain ⟨z,hz⟩:=align i F₂
  have hn:χ a₀⁻¹≠χ z⁻¹:=by rw [map_inv,map_inv,Ne,inv_inj];exact ha.sign hz hF
  have hi (g:G₂):twistedRes dyad z⁻¹ g∈cutGroup χ:=by
    change z⁻¹*resGal (Rat.castHom k₂) g*(z⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact hz.inside he g
  exact connect M hm hl hd hχ hi hn hv hb (weft_thread A he hx hw)
    hy hod (weft_zero A he hz hx) hu ht ho hr (hx.atSite F₁) Y₀ (weft_place A he ha hx) hY

#print axioms weft_thread
#print axioms weft_place
#print axioms weft_zero
#print axioms strict_connect
end DotsCT.Weave
end
