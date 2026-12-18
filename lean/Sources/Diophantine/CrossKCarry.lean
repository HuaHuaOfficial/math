import DotsCrossHRead
import DotsProjectiveHom

/-! Simultaneous projective specialization of the two independent roots.
The homogeneous addition formulas are used over the very same place
for the source and residue points. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.AstraFrob AstraSelmer WeierstrassCurve
open DotsCurve.Good (store inc drop Sp primitive affine_eq lift_entry normalize spec)
open scoped Classical WeierstrassCurve.Projective
variable {k : Type} [Field k] {ρ : ZI →+* k} {u t : k} {X Y : AA}

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
def Carries (ρ : ZI →+* k) (P : Points X Y) (Q : Points u t) : Prop :=
  ∃ v : Fin 3 → store ρ, (leg X Y).Nonsingular (inc ρ ∘ v) ∧
    (leg u t).Nonsingular (drop ρ ∘ v) ∧ toPoint (inc ρ ∘ v)=P ∧ toPoint (drop ρ ∘ v)=Q

theorem represented (u t : k) (P : Points u t) :
    ∃ p : Fin 3 → k, (leg u t).Nonsingular p ∧ toPoint p=P ∧ ∃ i, p i=1 := by
  cases P with
  | zero => exact ⟨![0,1,0],Projective.nonsingular_zero,Projective.Point.toAffine_zero,1,rfl⟩
  | some x y h =>
    have hp : (leg u t).Nonsingular ![x,y,1] := (Projective.nonsingular_some _ _).mpr h
    exact ⟨_,hp,Projective.Point.toAffine_some hp,2,rfl⟩

include ℓ in
theorem all_carried (hx : Sp ρ X u) (hy : Sp ρ Y t) (hd : (E u t).Δ≠0) (P : Points X Y) :
    ∃ Q : Points u t, Carries ρ P Q := by
  obtain ⟨p,hp,rfl,h₁⟩ := represented X Y P
  obtain ⟨v,⟨i,hi⟩,a,ha,hv⟩ := normalize (ℓ:=ℓ) ρ p h₁
  have hn : (leg X Y).Nonsingular (inc ρ ∘ v) := by
    rw [hv,Projective.nonsingular_smul _ ha.isUnit]
    exact hp
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  obtain ⟨L,hL,hL'⟩ := lift_entry hy
  have he : (leg M L).Equation v := by
    rw [←Projective.map_equation _ (f:=inc ρ) (fun _ _ h => Subtype.ext h),leg_map _ _ _ hM hL]
    exact hn.1
  have he' := he.map (drop ρ)
  rw [leg_map _ _ _ hM' hL'] at he'
  refine ⟨_,v,hn,smooth_proj hd he' ⟨i,hi ▸ one_ne_zero⟩,?_,rfl⟩
  rw [hv]
  exact Projective.Point.toAffine_smul p ha.isUnit

theorem spec_equiv {v w : Fin 3 → store ρ} (hv : (leg u t).Nonsingular (drop ρ ∘ v))
    (hw : (leg u t).Nonsingular (drop ρ ∘ w)) (he : (inc ρ ∘ v)≈(inc ρ ∘ w)) :
    (drop ρ ∘ v)≈(drop ρ ∘ w) := by
  have hc (i j : Fin 3) : drop ρ (v i)*drop ρ (w j)=drop ρ (v j)*drop ρ (w i) := by
    have h₀ : v i*w j=v j*w i := by
      apply Subtype.ext
      obtain ⟨a,ha⟩ := he
      have h₁ : (a:AA)*inc ρ (w i)=inc ρ (v i) := congrFun ha i
      have h₂ : (a:AA)*inc ρ (w j)=inc ρ (v j) := congrFun ha j
      change inc ρ (v i)*inc ρ (w j)=inc ρ (v j)*inc ρ (w i)
      rw [←h₁,←h₂]
      ring
    rw [←map_mul,←map_mul,h₀]
  obtain ⟨j,hj⟩ := primitive hw
  change drop ρ (w j)≠0 at hj
  have heq : (drop ρ (v j)/drop ρ (w j)) • (drop ρ ∘ w) = drop ρ ∘ v := by
    ext i
    change _ * drop ρ (w i)=drop ρ (v i)
    rw [div_mul_eq_mul_div,div_eq_iff hj,hc]
  have hn : drop ρ (v j)/drop ρ (w j)≠0 := by
    intro h
    rw [h,zero_smul] at heq
    obtain ⟨i,hi⟩ := primitive hv
    exact hi (congrFun heq.symm i)
  exact ⟨Units.mk0 _ hn,heq⟩

theorem Carries.unique {P : Points X Y} {Q R : Points u t}
    (h : Carries ρ P Q) (g : Carries ρ P R) : Q=R := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨w,hw,hw',he,rfl⟩ := g
  exact Projective.Point.toAffine_of_equiv (spec_equiv hv' hw' (affine_eq hv hw he.symm))

variable     {P Q : Points X Y} {R S : Points u t}

theorem Carries.double (h : Carries ρ P R) (hx : Sp ρ X u) (hy : Sp ρ Y t) :
    Carries ρ (P+P) (R+R) := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  obtain ⟨L,hL,hL'⟩ := lift_entry hy
  have ha := Projective.map_dblXYZ (W':=leg M L) (inc ρ) v
  have hb := Projective.map_dblXYZ (W':=leg M L) (drop ρ) v
  rw [leg_map _ _ _ hM hL,←Projective.add_self] at ha
  rw [leg_map _ _ _ hM' hL',←Projective.add_self] at hb
  refine ⟨(leg M L).dblXYZ v,?_,?_,?_,?_⟩
  · rw [←ha]; exact Projective.nonsingular_add hv hv
  · rw [←hb]; exact Projective.nonsingular_add hv' hv'
  · rw [←ha]; exact Projective.Point.toAffine_add hv hv
  · rw [←hb]; exact Projective.Point.toAffine_add hv' hv'

theorem Carries.plus (h : Carries ρ P R) (g : Carries ρ Q S)
    (hx : Sp ρ X u) (hy : Sp ρ Y t) (hne : R≠S) : Carries ρ (P+Q) (R+S) := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨w,hw,hw',rfl,rfl⟩ := g
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  obtain ⟨L,hL,hL'⟩ := lift_entry hy
  have hn : ¬(drop ρ ∘ v)≈(drop ρ ∘ w) := fun he => hne (Projective.Point.toAffine_of_equiv he)
  have hn' : ¬(inc ρ ∘ v)≈(inc ρ ∘ w) := fun he => hn (spec_equiv hv' hw' he)
  have ha := Projective.map_addXYZ (W':=leg M L) (inc ρ) v w
  have hb := Projective.map_addXYZ (W':=leg M L) (drop ρ) v w
  rw [leg_map _ _ _ hM hL,←Projective.add_of_not_equiv hn'] at ha
  rw [leg_map _ _ _ hM' hL',←Projective.add_of_not_equiv hn] at hb
  refine ⟨(leg M L).addXYZ v w,?_,?_,?_,?_⟩
  · rw [←ha]; exact Projective.nonsingular_add hv hw
  · rw [←hb]; exact Projective.nonsingular_add hv' hw'
  · rw [←ha]; exact Projective.Point.toAffine_add hv hw
  · rw [←hb]; exact Projective.Point.toAffine_add hv' hw'

theorem at_infinity (ρ : ZI →+* k) (X Y : AA) (u t : k) :
    Carries ρ (0:Points X Y) (0:Points u t) := by
  let v : Fin 3 → store ρ := ![0,1,0]
  have hv : inc ρ ∘ v=![0,1,0] := by rw [show v=![0,1,0] from rfl,Projective.comp_fin3,map_zero,map_one]
  have hr : drop ρ ∘ v=![0,1,0] := by rw [show v=![0,1,0] from rfl,Projective.comp_fin3,map_zero,map_one]
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [hv]; exact Projective.nonsingular_zero
  · rw [hr]; exact Projective.nonsingular_zero
  · rw [hv]; exact Projective.Point.toAffine_zero
  · rw [hr]; exact Projective.Point.toAffine_zero

theorem at_affine {x y : AA} {a b : k} (hx : Sp ρ x a) (hy : Sp ρ y b)
    (h : (E X Y).Nonsingular x y) (g : (E u t).Nonsingular a b) :
    Carries ρ (.some x y h) (.some a b g) := by
  obtain ⟨A,hA,hA'⟩ := lift_entry hx
  obtain ⟨B,hB,hB'⟩ := lift_entry hy
  let v : Fin 3 → store ρ := ![A,B,1]
  have hv : inc ρ ∘ v=![x,y,1] := by
    rw [show v=![A,B,1] from rfl,Projective.comp_fin3,hA,hB,map_one]
  have hr : drop ρ ∘ v=![a,b,1] := by
    rw [show v=![A,B,1] from rfl,Projective.comp_fin3,hA',hB',map_one]
  have ha : (leg X Y).Nonsingular ![x,y,1] := (Projective.nonsingular_some _ _).mpr h
  have hb : (leg u t).Nonsingular ![a,b,1] := (Projective.nonsingular_some _ _).mpr g
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [hv]; exact ha
  · rw [hr]; exact hb
  · rw [hv]; exact Projective.Point.toAffine_some ha
  · rw [hr]; exact Projective.Point.toAffine_some hb


#print axioms all_carried
#print axioms Carries.unique
#print axioms Carries.double
#print axioms Carries.plus
#print axioms at_affine
end DotsLift.CrossPrime.Triad
