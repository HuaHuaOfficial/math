import ReciprocalSums.Diophantine.PlaceValuation

/-! Every affine representative (including the zero section)
has a primitive integral projective lift. Transport between charts
is by a unit in the fraction field, not in the residue field. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer TateImage
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

include ℓ in
theorem scale_steps (ρ : ZI →+* k) (p : Fin 3 → AA) (h : ∃ i, p i=1)
    (s : Finset (Fin 3)) :
    ∃ u : AA, u≠0 ∧ (∃ i, u*p i=1) ∧ ∀ i ∈ s, u*p i∈store ρ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simpa using h,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,hi,hs⟩ := ih
    by_cases hm : u*p i∈store ρ
    · refine ⟨u,hu,hi,?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨hm,hs⟩
    have hn : u*p i≠0 := fun he => hm (he.symm ▸ (store ρ).zero_mem)
    have hv := (valuation (ℓ:=ℓ) ρ _).resolve_left hm
    have he : (u*p i)⁻¹*u*p i=1 := by rw [mul_assoc,inv_mul_cancel₀ hn]
    refine ⟨_,mul_ne_zero (inv_ne_zero hn) hu,⟨i,he⟩,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨by rw [he]; exact (store ρ).one_mem,
      fun j hj => by rw [mul_assoc]; exact (store ρ).mul_mem hv (hs j hj)⟩

abbrev inc (ρ : ZI →+* k) := (store ρ).subtype

include ℓ in
theorem normalize (ρ : ZI →+* k) (p : Fin 3 → AA) (h : ∃ i, p i=1) :
    ∃ v : Fin 3 → store ρ, (∃ i, (drop ρ ∘ v) i=1) ∧
      ∃ u : AA, u≠0 ∧ inc ρ ∘ v=u • p := by
  obtain ⟨u,hu,⟨i,hi⟩,hs⟩ := scale_steps (ℓ:=ℓ) ρ p h Finset.univ
  let v : Fin 3 → store ρ := fun j => ⟨u*p j,hs j (Finset.mem_univ j)⟩
  exact ⟨v,⟨i,by rw [Function.comp_apply,show v i=1 from Subtype.ext hi,map_one]⟩,u,hu,rfl⟩

open WeierstrassCurve
def leg {R : Type} [CommRing R] (x : R) : Projective R := ⟨0,-(1+x),0,x,0⟩

theorem leg_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    {u : S} (hu : f x=u) : (leg x).map f=leg u := by
  ext <;> simp [leg,Projective.map,hu]

abbrev toPoint {v : k} (p : Fin 3 → k) : Points v := Projective.Point.toAffine (leg v) p

theorem primitive {W : Projective k} {p : Fin 3 → k} (hp : W.Nonsingular p) :
    ∃ i, p i≠0 := by
  by_cases he : p 2=0
  · exact ⟨1,Projective.Y_ne_zero_of_Z_eq_zero hp he⟩
  exact ⟨2,he⟩

theorem smooth_proj {u : k} {p : Fin 3 → k} (hd : (E u).Δ≠0)
    (he : (leg u).Equation p) (hn : ∃ i, p i≠0) : (leg u).Nonsingular p := by
  by_cases hz : p 2=0
  · have hx := Projective.X_eq_zero_of_Z_eq_zero he hz
    have hy : p 1≠0 := by
      intro hy
      obtain ⟨i,hi⟩ := hn
      fin_cases i <;> contradiction
    rw [Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨he,Or.inr ?_⟩
    simpa only [hx,mul_zero,zero_mul,add_zero,zero_pow two_ne_zero,sub_zero] using pow_ne_zero 2 hy
  rw [Projective.nonsingular_of_Z_ne_zero hz]
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    ((Projective.equation_of_Z_ne_zero hz).mp he)

variable {X : AA} {u : k}
def Carries (ρ : ZI →+* k) (P : Points X) (Q : Points u) : Prop :=
  ∃ v : Fin 3 → store ρ, (leg X).Nonsingular (inc ρ ∘ v) ∧
    (leg u).Nonsingular (drop ρ ∘ v) ∧ toPoint (inc ρ ∘ v)=P ∧ toPoint (drop ρ ∘ v)=Q

theorem represented (u : k) (P : Points u) :
    ∃ p : Fin 3 → k, (leg u).Nonsingular p ∧ toPoint p=P ∧ ∃ i, p i=1 := by
  cases P with
  | zero => exact ⟨![0,1,0],Projective.nonsingular_zero,Projective.Point.toAffine_zero,1,rfl⟩
  | some x y h =>
    have hp : (leg u).Nonsingular ![x,y,1] := (Projective.nonsingular_some _ _).mpr h
    exact ⟨_,hp,Projective.Point.toAffine_some hp,2,rfl⟩

theorem lift_entry (h : Sp ρ X u) :
    ∃ v : store ρ, inc ρ v=X ∧ drop ρ v=u :=
  ⟨⟨X,⟨u,h⟩⟩,rfl,(spec ρ _).unique h⟩

include ℓ in
theorem all_carried (hx : Sp ρ X u) (hd : (E u).Δ≠0) (P : Points X) :
    ∃ Q : Points u, Carries ρ P Q := by
  obtain ⟨p,hp,rfl,h₁⟩ := represented X P
  obtain ⟨v,⟨i,hi⟩,a,ha,hv⟩ := normalize (ℓ:=ℓ) ρ p h₁
  have hn : (leg X).Nonsingular (inc ρ ∘ v) := by
    rw [hv,Projective.nonsingular_smul _ ha.isUnit]
    exact hp
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  have he : (leg M).Equation v := by
    rw [←Projective.map_equation _ (f:=inc ρ) (fun _ _ h => Subtype.ext h),leg_map _ _ hM]
    exact hn.1
  have he' := he.map (drop ρ)
  rw [leg_map _ _ hM'] at he'
  refine ⟨_,v,hn,smooth_proj hd he' ⟨i,hi ▸ one_ne_zero⟩,?_,rfl⟩
  rw [hv]
  exact Projective.Point.toAffine_smul p ha.isUnit

end ReciprocalSums.EllipticCurves.Good
