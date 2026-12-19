import ReciprocalSums.Descent.QuadraticForms.Labels
import ReciprocalSums.DescentCohomology.CTQuay
import ReciprocalSums.DescentCohomology.CTSplitLocal
import ReciprocalSums.WeilPairing.Low

/-! Transport the two fixed Q₂ embeddings of the actual cut field back
to every conjugate restriction. Endpoints are geometric points, not
assumed torsion, and the cochain stays literally the same. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups IntermediateField WeierstrassCurve
open scoped Classical
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F' : cutField χ→+*k} {a b:G}

def Aligned (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F:cutField χ→+*k) (a:G) : Prop :=
  ∀x:AA,closureMap (Rat.castHom k) (a x)=closureMap F (i x)

theorem align (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (F:cutField χ→+*k) :
    ∃a:G,Aligned i F a:=by
  let f:AA→+*Ω k:=closureMap (Rat.castHom k)
  let j:AA→+*Ω k:=(closureMap F).comp i.toRingEquiv.toRingHom
  letI : Algebra AA (Ω k):=f.toAlgebra
  letI : IsScalarTower ℚ AA (Ω k):=IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨j.toRatAlgHom.restrictNormal' AA,j.toRatAlgHom.restrictNormal_commutes AA⟩

theorem Aligned.sign (ha:Aligned i F a) (hb:Aligned i F' b) (hf:F≠F') : χ a≠χ b:=by
  intro he
  have h:b⁻¹*a∈cutGroup χ:=by
    change χ (b⁻¹*a)=1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  apply hf
  apply RingHom.ext
  intro x
  apply (ι k).injective
  have hx:(b⁻¹) (a x.val)=x.val:=(mem_fixedField_iff _ _).mp x.property _ h
  have hx':a x.val=b x.val:=by
    calc
      _ = b ((b⁻¹) (a x.val)) := by rw [←AlgEquiv.mul_apply b b⁻¹,mul_inv_cancel,AlgEquiv.one_apply]
      _ = _ := congrArg b hx
  have hy:closureMap F (i x.val)=closureMap F' (i x.val):=by
    rw [←ha _,←hb _,hx']
  change closureMap F (i (algebraMap (cutField χ) AA x))=
      closureMap F' (i (algebraMap (cutField χ) AA x)) at hy
  rw [i.commutes] at hy
  exact ((over_base F x).symm.trans hy).trans (over_base F' x)

theorem Aligned.restrict (ha:Aligned i F a) (he:Intertwines i ρ) (σ:Γ k) :
    a⁻¹*resGal (Rat.castHom k) σ*a=(ρ (resGal F σ)).val:=by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply AlgEquiv.ext
  intro x
  apply (closureMap (Rat.castHom k)).injective
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,ha]
  erw [over_act,ha,he,over_act]

theorem Aligned.inside (ha:Aligned i F a) (he:Intertwines i ρ) (σ:Γ k) :
    a⁻¹*resGal (Rat.castHom k) σ*a∈cutGroup χ:=by
  rw [ha.restrict he σ,←cut_fixing]
  exact (ρ (resGal F σ)).property

def here (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ) :
    Geom m→+Geom (m:cutField χ):=
  pointHom i.toRingHom (by simp)

theorem Aligned.point (ha:Aligned i F a) (P:Geom m) :
    branchAt m a P=place m F (here i m P):=by
  cases P with
  | zero=>rfl
  | some x y h=>
    have h₁:i.toRingHom (ι ℚ m)=ι (cutField χ) (m:cutField χ):=by simp
    have h₂:closureMap F (ι (cutField χ) (m:cutField χ))=ι k (m:k):=
      (over_base F _).trans (congrArg (ι k) (map_ratCast F m))
    change onPoints (closureMap (Rat.castHom k)) (over_base (Rat.castHom k) m)
      (act m a (.some x y h))=onPoints (closureMap F) h₂
        (onPoints i.toRingHom h₁ (.some x y h))
    rw [act_some,onPoints_some,onPoints_some,onPoints_some,Affine.Point.some.injEq]
    exact ⟨ha x,ha y⟩

theorem Aligned.from_one (ha:Aligned i F a) (he:Intertwines i ρ)
    {x:Γ (cutField χ)→Geom (m:cutField χ)} {y:G→Geom m}
    (hy:∀σ,here i m (y (ρ σ).val)=x σ)
    (h:∃P:Geom (m:k),∀σ:Γ k,place m F (x (resGal F σ))=act (m:k) σ P-P) :
    ∃P:Geom (m:k),∀σ:Γ k,branchAt m a (y (a⁻¹*resGal (Rat.castHom k) σ*a))=act (m:k) σ P-P:=by
  obtain ⟨P,hP⟩:=h
  refine ⟨P,fun σ=>?_⟩
  rw [ha.restrict he,ha.point,hy,hP]

theorem switch {y:G→Geom m}
    (h:∀s∈cutGroup χ,∀v∈cutGroup χ,y (s*v)=act m s (y v)+y s)
    (hi:∀σ:Γ k,a⁻¹*resGal (Rat.castHom k) σ*a∈cutGroup χ)
    (hp:∃P:Geom (m:k),∀σ:Γ k,branchAt m a (y (a⁻¹*resGal (Rat.castHom k) σ*a))=act (m:k) σ P-P)
    (ht:χ b=χ a) :
    ∃P:Geom (m:k),∀σ:Γ k,branchAt m b (y (b⁻¹*resGal (Rat.castHom k) σ*b))=act (m:k) σ P-P:=by
  let t:=a⁻¹*b
  have ht':t∈cutGroup χ:=by
    change χ (a⁻¹*b)=1
    rw [map_mul,map_inv,ht,inv_mul_cancel]
  obtain ⟨P,hP⟩:=hp
  refine ⟨P+branchAt m a (y t),fun σ=>?_⟩
  let v:=a⁻¹*resGal (Rat.castHom k) σ*a
  let u:=b⁻¹*resGal (Rat.castHom k) σ*b
  have he:t*u=v*t:=by dsimp [t,v,u];group
  have hu:u∈cutGroup χ:=by
    have : u=t⁻¹*(v*t):=by rw [←he,inv_mul_cancel_left]
    rw [this]
    exact (cutGroup χ).mul_mem ((cutGroup χ).inv_mem ht')
      ((cutGroup χ).mul_mem (hi σ) ht')
  have hy:act m t (y u)+y t=act m v (y t)+y v:=
    (h t ht' u hu).symm.trans ((congrArg y he).trans (h v (hi σ) t ht'))
  have h₁:branchAt m a (act m t (y u))=branchAt m b (y u):=by
    change mapGeom (Rat.castHom k) m (act m a (act m (a⁻¹*b) (y u)))=_
    rw [←act_mul,mul_inv_cancel_left]
    <;> rfl
  have h₂:branchAt m a (act m v (y t))=act (m:k) σ (branchAt m a (y t)):=by
    change mapGeom (Rat.castHom k) m (act m a (act m (a⁻¹*resGal (Rat.castHom k) σ*a) (y t)))=_
    rw [←act_mul,←mul_assoc,mul_inv_cancel_left,act_mul,mapGeom_act]
    <;> rfl
  have hw:=congrArg (branchAt m a) hy
  rw [map_add,h₁,map_add,h₂,show branchAt m a (y v)=_ from hP σ] at hw
  change branchAt m b (y u)=_
  rw [eq_sub_of_add_eq hw,act_add]
  abel

theorem both_places (he:Intertwines i ρ) (hf:F≠F')
    {x:Γ (cutField χ)→Geom (m:cutField χ)} {y:G→Geom m}
    (hy:∀σ,here i m (y (ρ σ).val)=x σ)
    (h:∀s∈cutGroup χ,∀v∈cutGroup χ,y (s*v)=act m s (y v)+y s)
    (h₁:∃P:Geom (m:k),∀σ:Γ k,place m F (x (resGal F σ))=act (m:k) σ P-P)
    (h₂:∃P:Geom (m:k),∀σ:Γ k,place m F' (x (resGal F' σ))=act (m:k) σ P-P)
    (z:G) :
    ∃P:Geom (m:k),∀σ:Γ k,branchAt m z (y (z⁻¹*resGal (Rat.castHom k) σ*z))=act (m:k) σ P-P:=by
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  by_cases hz:χ z=χ a
  · exact switch h (ha.inside he) (ha.from_one he hy h₁) hz
  have hab:=ha.sign hb hf
  have hzb:χ z=χ b:=by
    rcases Int.units_eq_one_or (χ a) with e|e
    · exact ((Int.units_eq_one_or _).resolve_left (e ▸ hz)).trans
        ((Int.units_eq_one_or _).resolve_left (e ▸ hab.symm)).symm
    exact ((Int.units_eq_one_or _).resolve_right (e ▸ hz)).trans
        ((Int.units_eq_one_or _).resolve_right (e ▸ hab.symm)).symm
  exact switch h (hb.inside he) (hb.from_one he hy h₂) hzb

end ReciprocalSums.EllipticCurves.Tower.Binary.Port
