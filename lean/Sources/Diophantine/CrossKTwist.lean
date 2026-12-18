import DotsCrossKScale
import DotsCrossKPrimary
import DotsCharacterSystems

/-! Transport under the quadratic character on BOTH geometric points
and every local group. The Selmer equivalence uses the very same
global square root restricted through the chosen embeddings. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve (atSite placeMap)
open DotsCurve.Center G5.CTSk WeierstrassCurve
open AstraSelmer (Ω Γ ι sign sign_one sign_neg_one map_sign Quad Cuts closureMap over_base over_act)
open scoped Classical

section Invert
variable {D F : System}

def reverseMap (a : System.Map D F) (h : Function.Bijective a.f)
    (h' : ∀ v, Function.Bijective (a.g v)) : System.Map F D :=
  let u := AddEquiv.ofBijective a.f h
  let u' := fun v => AddEquiv.ofBijective (a.g v) (h' v)
  { f := u.symm.toAddMonoidHom
    g := fun v => (u' v).symm.toAddMonoidHom
    eq := by
      intro σ P
      change u.symm (F.ρ σ P) = D.ρ σ (u.symm P)
      apply u.injective
      rw [u.apply_symm_apply]
      exact (a.eq σ (u.symm P) |>.trans (congrArg (F.ρ σ) (u.apply_symm_apply P))).symm
    eqv := by
      intro v σ P
      change (u' v).symm (F.ρv v σ P) = D.ρv v σ ((u' v).symm P)
      apply (u' v).injective
      rw [AddEquiv.apply_symm_apply]
      exact (a.eqv v σ ((u' v).symm P) |>.trans
        (congrArg (F.ρv v σ) ((u' v).apply_symm_apply P))).symm
    map := by
      intro v P
      change D.r v (u.symm P) = (u' v).symm (F.r v P)
      apply (u' v).injective
      rw [AddEquiv.apply_symm_apply]
      exact (a.map v (u.symm P)).symm.trans (congrArg (F.r v) (u.apply_symm_apply P)) }

def onSelEquiv (a : System.Map D F) (h : Function.Bijective a.f)
    (h' : ∀ v, Function.Bijective (a.g v)) : D.Sel ≃+ F.Sel where
  toFun := a.onSel
  invFun := (reverseMap a h h').onSel
  left_inv := by
    intro x
    rw [←System.Map.onSel_comp]
    apply Eq.trans _ (one_smul ℕ x)
    apply System.Map.multiple
    intro P
    exact ((AddEquiv.ofBijective a.f h).symm_apply_apply P).trans (one_smul ℕ P).symm
  right_inv := by
    intro x
    rw [←System.Map.onSel_comp]
    apply Eq.trans _ (one_smul ℕ x)
    apply System.Map.multiple
    intro P
    exact ((AddEquiv.ofBijective a.f h).apply_symm_apply P).trans (one_smul ℕ P).symm
  map_add' := map_add _

end Invert

section Coordinates
variable {k : Type} [Field k] {α β A B : k} {r : Ω k}

theorem conjugate_scale (hr : r ≠ 0) (hA : ι k A=r^2*ι k α) (hB : ι k B=r^2*ι k β)
    (σ : Γ k) (c : ℤˣ) (hc : σ r=sign (Ω k) c*r) (P : Geom α β) :
    reframe hr hA hB (System.twistOp c (actHom (stable α β) σ) P) =
      act (stable A B) σ (reframe hr hA hB P) := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · rw [sign_one,one_mul] at hc
    rw [System.twistOp,ite_eq_left rfl]
    cases P with
    | zero => rfl
    | some x y h =>
      change swivel hr hA hB (act (stable α β) σ (.some x y h)) =
        act (stable A B) σ (swivel hr hA hB (.some x y h))
      erw [act_some,swivel_some,swivel_some,act_some,Affine.Point.some.injEq,
        map_mul,map_mul,map_pow,map_pow,hc]
      exact ⟨rfl,rfl⟩
  rw [sign_neg_one,neg_one_mul] at hc
  rw [System.twistOp,ite_eq_right (by decide : (-1:ℤˣ)≠1)]
  cases P with
  | zero => rfl
  | some x y h =>
    change swivel hr hA hB (-act (stable α β) σ (.some x y h)) =
      act (stable A B) σ (swivel hr hA hB (.some x y h))
    erw [act_some,Affine.Point.neg_some,swivel_some,swivel_some,act_some,
      Affine.Point.some.injEq,neg_y,map_mul,map_mul,map_pow,map_pow,hc]
    constructor <;> ring

end Coordinates

section Arithmetic
variable {α β A B d : ℚ} {r : Ω ℚ} {χ : Quad ℚ}

private theorem loc_ne (hr : r≠0) (v : DotsCurve.Site) :
    closureMap (placeMap v) r ≠ 0 :=
  (map_ne_zero_iff _ (closureMap (placeMap v)).injective).mpr hr

private theorem loc_same (hA : ι ℚ A=r^2*ι ℚ α) (v : DotsCurve.Site) :
    ι (atSite v) (placeMap v A) = (closureMap (placeMap v) r)^2 * ι (atSite v) (placeMap v α) := by
  rw [←over_base,←over_base,hA,map_mul,map_pow]

def scaleMap (hr : r ≠ 0) (hs : ∀ σ : Γ ℚ, σ r=sign (Ω ℚ) (χ σ)*r)
    (hA : ι ℚ A=r^2*ι ℚ α) (hB : ι ℚ B=r^2*ι ℚ β) :
    System.Map ((diagram α β).twist χ) (diagram A B) where
  f := reframe hr hA hB
  g v := reframe (loc_ne hr v) (loc_same hA v) (loc_same hB v)
  eq σ := conjugate_scale hr hA hB σ _ (hs σ)
  eqv v σ := conjugate_scale (loc_ne hr v) (loc_same hA v) (loc_same hB v)
    σ (χ (AstraSelmer.resGal (placeMap v) σ)) (by rw [←over_act,hs,map_mul,map_sign])
  map v P := by
    change specialize (tri A B) (atSite v) (reframe hr hA hB P) =
      reframe (loc_ne hr v) (loc_same hA v) (loc_same hB v)
        (specialize (tri α β) (atSite v) P)
    cases P with
    | zero => rfl
    | some x y h =>
      change specialize (tri A B) (atSite v) (swivel hr hA hB (.some x y h)) =
        swivel (loc_ne hr v) (loc_same hA v) (loc_same hB v)
          (specialize (tri α β) (atSite v) (.some x y h))
      erw [swivel_some,specialize_some,specialize_some,swivel_some,Affine.Point.some.injEq]
      exact ⟨by rw [map_mul,map_pow],by rw [map_mul,map_pow]⟩

def scaleEquiv (hr : r ≠ 0) (hs : ∀ σ : Γ ℚ, σ r=sign (Ω ℚ) (χ σ)*r)
    (hA : ι ℚ A=r^2*ι ℚ α) (hB : ι ℚ B=r^2*ι ℚ β) :
    ((diagram α β).twist χ).Sel ≃+ SelInf A B :=
  onSelEquiv (scaleMap hr hs hA hB) (reframe_bijective hr hA hB)
    (fun v => reframe_bijective (loc_ne hr v) (loc_same hA v) (loc_same hB v))

def twist_iso (α β : ℚ) (h : Cuts d χ) :
    ((diagram α β).twist χ).Sel ≃+ SelInf (d*α) (d*β) :=
  let hr := Classical.choose_spec h
  scaleEquiv hr.1 hr.2.2 (by rw [map_mul,hr.2.1]) (by rw [map_mul,hr.2.1])

theorem twist_exponent (h : Cuts d χ)
    (ht : ∀ z : SelInf (d*α) (d*β), (2:ℕ) • z=0)
    (x : ((diagram α β).twist χ).Sel) : (2:ℕ) • x=0 := by
  apply (twist_iso α β h).injective
  rw [map_nsmul,map_zero,ht]

end Arithmetic
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.onSelEquiv
#print axioms DotsLift.CrossPrime.Triad.conjugate_scale
#print axioms DotsLift.CrossPrime.Triad.scaleMap
#print axioms DotsLift.CrossPrime.Triad.twist_iso
#print axioms DotsLift.CrossPrime.Triad.twist_exponent
