import ReciprocalSums.PrimeSelection.CrossPPlace
import ReciprocalSums.Descent.LocalPlaces

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (ι Γ Ω Quad closureMap resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned align)
open WeierstrassCurve
open Artin (act act_add act_mul)
open scoped Classical
local notation "k" => ℚ_[2]
variable {α β:ℚ} {χ:Quad ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {a b:GI}

def here (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) :
    Geom α β →+ Geom (α:cutField χ) (β:cutField χ) :=
  G5.CTSk.pointHom i.toRingHom (model_map i.toRingHom (by simp) (by simp))

theorem here_apply (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) (P:Geom α β) :
    here i α β P = G5.CTSk.onPoints i.toRingHom (model_map i.toRingHom
      (show i.toRingHom (ι ℚ α) = ι (cutField χ) (α:cutField χ) by simp)
      (show i.toRingHom (ι ℚ β) = ι (cutField χ) (β:cutField χ) by simp)) P := rfl

theorem here_exact (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) :
    Function.Bijective (here i α β) := by
  have h₁:i.symm.toRingHom (ι (cutField χ) (α:cutField χ))=ι ℚ α:=by simp
  have h₂:i.symm.toRingHom (ι (cutField χ) (β:cutField χ))=ι ℚ β:=by simp
  let j:=G5.CTSk.onPoints i.symm.toRingHom (model_map _ h₁ h₂)
  have hl:Function.LeftInverse j (here i α β):=by
    intro P
    cases P with
    | zero=>rfl
    | some x y hx=>
      simp only [j,here_apply]
      erw [G5.CTSk.onPoints_some,Affine.Point.some.injEq]
      exact ⟨i.symm_apply_apply x,i.symm_apply_apply y⟩
  refine ⟨hl.injective,fun P=>⟨j P,?_⟩⟩
  cases P with
  | zero=>rfl
  | some x y hx=>
    simp only [j,here_apply]
    erw [G5.CTSk.onPoints_some,Affine.Point.some.injEq]
    exact ⟨i.apply_symm_apply x,i.apply_symm_apply y⟩

theorem here_act (he:Intertwines i ρ) (σ:Γ (cutField χ)) (P:Geom α β) :
    here i α β (act α β (ρ σ).val P)=
      act (α:cutField χ) (β:cutField χ) σ (here i α β P) := by
  cases P with
  | zero=>rfl
  | some x y hx=>
    simp only [here_apply]
    unfold act
    erw [G5.CTSk.act_some,G5.CTSk.onPoints_some,G5.CTSk.onPoints_some,
      G5.CTSk.act_some,Affine.Point.some.injEq]
    exact ⟨he σ x,he σ y⟩

theorem aligned_branch (ha:Aligned i F a) (P:Geom α β) :
    branchAt α β a P=convertAt α β F (here i α β P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    have e : ∀ {a b x y x' y':Ω k} {h:(E a b).Nonsingular x y} {h':(E a b).Nonsingular x' y'},
        x=x' → y=y' → (.some x y h : Points a b)=.some x' y' h' :=
      fun hx hy => by rw [Affine.Point.some.injEq]; exact ⟨hx,hy⟩
    exact e (ha x) (ha y)

theorem aligned_point (pk:Packet α β) (ha:Aligned i F a) (P:Geom α β) :
    place pk F (here i α β P) = Disk.back β pk.disk a P := by
  simp only [place,Disk.back,AddMonoidHom.comp_apply,aligned_branch ha]

theorem from_one (pk:Packet α β) (ha:Aligned i F a) (he:Intertwines i ρ)
    {x:Γ (cutField χ)→Geom (α:cutField χ) (β:cutField χ)} {y:GI→Geom α β}
    (hy:∀σ,here i α β (y (ρ σ).val)=x σ)
    (h:∃P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k),∀σ:Γ k,place pk F (x (resGal F σ))=
      ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P-P) :
    ∃P:Geom (α:k) (β:k),∀σ:Γ k,branchAt α β a (y (a⁻¹*resGal (Rat.castHom k) σ*a))=
      act (α:k) (β:k) σ P-P:=by
  obtain ⟨P,hP⟩:=h
  refine ⟨Disk.overA pk.disk β P,fun σ=>?_⟩
  rw [ha.restrict he,aligned_branch ha,hy]
  change _ = G5.CTSk.act (stable (α:k) (β:k)) σ (Disk.overA pk.disk β P) - _
  rw [Disk.act_turn,←map_sub,←hP]
  exact ((Disk.overA pk.disk β).apply_symm_apply _).symm

theorem switch {y:GI→Geom α β}
    (h:∀s∈cutGroup χ,∀v∈cutGroup χ,y (s*v)=act α β s (y v)+y s)
    (hi:∀σ:Γ k,a⁻¹*resGal (Rat.castHom k) σ*a∈cutGroup χ)
    (hp:∃P:Geom (α:k) (β:k),∀σ:Γ k,branchAt α β a (y (a⁻¹*resGal (Rat.castHom k) σ*a))=act (α:k) (β:k) σ P-P)
    (ht:χ b=χ a) :
    ∃P:Geom (α:k) (β:k),∀σ:Γ k,branchAt α β b (y (b⁻¹*resGal (Rat.castHom k) σ*b))=act (α:k) (β:k) σ P-P:=by
  let t:=a⁻¹*b
  have ht':t∈cutGroup χ:=by
    change χ (a⁻¹*b)=1
    rw [map_mul,map_inv,ht,inv_mul_cancel]
  obtain ⟨P,hP⟩:=hp
  refine ⟨P+branchAt α β a (y t),fun σ=>?_⟩
  let v:=a⁻¹*resGal (Rat.castHom k) σ*a
  let u:=b⁻¹*resGal (Rat.castHom k) σ*b
  have he:t*u=v*t:=by dsimp [t,v,u];group
  have hu:u∈cutGroup χ:=by
    have : u=t⁻¹*(v*t):=by rw [←he,inv_mul_cancel_left]
    rw [this]
    exact (cutGroup χ).mul_mem ((cutGroup χ).inv_mem ht')
      ((cutGroup χ).mul_mem (hi σ) ht')
  have hy:act α β t (y u)+y t=act α β v (y t)+y v:=
    (h t ht' u hu).symm.trans ((congrArg y he).trans (h v (hi σ) t ht'))
  have h₁:branchAt α β a (act α β t (y u))=branchAt α β b (y u):=by
    change (diagram α β).r dyad (act α β a (act α β (a⁻¹*b) (y u)))=_
    rw [←act_mul,mul_inv_cancel_left]
    <;> rfl
  have h₂:branchAt α β a (act α β v (y t))=act (α:k) (β:k) σ (branchAt α β a (y t)):=
    branch_action α β a σ (y t)
  have hw:=congrArg (branchAt α β a) hy
  rw [map_add,h₁,map_add,h₂,show branchAt α β a (y v)=_ from hP σ] at hw
  change branchAt α β b (y u)=_
  rw [eq_sub_of_add_eq hw,act_add]
  abel

theorem both_places (pk:Packet α β) (he:Intertwines i ρ) (hf:F≠F')
    {x:Γ (cutField χ)→Geom (α:cutField χ) (β:cutField χ)} {y:GI→Geom α β}
    (hy:∀σ,here i α β (y (ρ σ).val)=x σ)
    (h:∀s∈cutGroup χ,∀v∈cutGroup χ,y (s*v)=act α β s (y v)+y s)
    (h₁:∃P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k),∀σ:Γ k,place pk F (x (resGal F σ))=ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P-P)
    (h₂:∃P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k),∀σ:Γ k,place pk F' (x (resGal F' σ))=ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P-P)
    (z:GI) :
    ∃P:Geom (α:k) (β:k),∀σ:Γ k,branchAt α β z (y (z⁻¹*resGal (Rat.castHom k) σ*z))=act (α:k) (β:k) σ P-P:=by
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  by_cases hz:χ z=χ a
  · exact switch h (ha.inside he) (from_one pk ha he hy h₁) hz
  have hab:=ha.sign hb hf
  have hzb:χ z=χ b:=by
    rcases Int.units_eq_one_or (χ a) with e|e
    · exact ((Int.units_eq_one_or _).resolve_left (e ▸ hz)).trans
        ((Int.units_eq_one_or _).resolve_left (e ▸ hab.symm)).symm
    exact ((Int.units_eq_one_or _).resolve_right (e ▸ hz)).trans
        ((Int.units_eq_one_or _).resolve_right (e ▸ hab.symm)).symm
  exact switch h (hb.inside he) (from_one pk hb he hy h₂) hzb

end ReciprocalSums.CrossPrime.Triad.Bank
end
