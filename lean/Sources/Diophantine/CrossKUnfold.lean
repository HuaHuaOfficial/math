import DotsCrossKTwist
import DotsCrossKRow

/-! Work over one fixed geometric group even on the companion.
The square-class digits stay in precisely their original order. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk DotsCurve.Center WeierstrassCurve
open AstraSelmer (Γ Ω ι Cuts Quad sign emb_zero)
open scoped Classical

theorem swivel_torsion {k : Type} [Field k] [CharZero k] {α β A B r : k}
    (hr : r≠0) (hA : A=r^2*α) (hB : B=r^2*β)
    (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (ha' : A≠0) (hb' : B≠0) (hab' : A≠B) (u v : ℤˣ) :
    reframe hr hA hB (torsion ha hb hab u v) = torsion ha' hb' hab' u v := by
  change swivel hr hA hB _=_
  rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl
  · rw [tor11,tor11,swivel_zero]
  · rw [tor1n,tor1n,T₀,T₀,swivel_some,Affine.Point.some.injEq]; exact ⟨mul_zero _,mul_zero _⟩
  · rw [torn1,torn1,Ta,Ta,swivel_some,Affine.Point.some.injEq]; exact ⟨hA.symm,mul_zero _⟩
  · rw [tornn,tornn,Tb,Tb,swivel_some,Affine.Point.some.injEq]; exact ⟨hB.symm,mul_zero _⟩

variable {α β A B p Y d : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
  {ξ η ζ δ χ : Quad ℚ}

def TwistedLift (χ ξ η : Quad ℚ) : Prop :=
  ∃ f : ((diagram α β).twist χ).cycles, (∀ σ, (4:ℕ) • f.val σ=0) ∧
    ∀ σ, (2:ℕ) • f.val σ=geomTor ha hb hab (ξ σ) (η σ)

theorem actual_law (f : ((diagram α β).twist χ).cycles) (σ τ : Γ ℚ) :
    let T : Γ ℚ → Geom α β := f.val
    T (σ*τ) = T σ + (χ σ:ℤ) • act (stable α β) σ (T τ) := by
  intro T
  have ht : T (σ*τ) = System.twistOp (χ σ) (actHom (stable α β) σ) (T τ) + T σ :=
    f.property.1 σ τ
  rw [ht,add_comm]
  rcases Int.units_eq_one_or (χ σ) with h|h
  · rw [h,System.twistOp,if_pos rfl,Units.val_one,one_zsmul] <;> rfl
  rw [h,System.twistOp,if_neg (by decide : (-1:ℤˣ)≠1),Units.val_neg,Units.val_one,
    neg_one_zsmul] <;> rfl

theorem unscale_lift {r : Ω ℚ} (hr : r≠0) (hs : ∀ σ : Γ ℚ, σ r=sign (Ω ℚ) (χ σ)*r)
    (hA : ι ℚ A=r^2*ι ℚ α) (hB : ι ℚ B=r^2*ι ℚ β)
    (ha' : A≠0) (hb' : B≠0) (hab' : A≠B) (h : Elevated ha' hb' hab' ξ η) :
    TwistedLift ha hb hab χ ξ η := by
  let a := scaleMap hr hs hA hB
  have hf : Function.Bijective a.f := reframe_bijective hr hA hB
  have hg : ∀ v, Function.Bijective (a.g v) := fun _ => reframe_bijective _ _ _
  let t := reverseMap a hf hg
  obtain ⟨f,h4,h2⟩ := h
  have hback (σ : Γ ℚ) : a.f ((t.push f).val σ) = f.val σ :=
    (AddEquiv.ofBijective a.f hf).apply_symm_apply _
  refine ⟨t.push f,fun σ => hf.injective ?_,fun σ => hf.injective ?_⟩
  · rw [map_nsmul,hback,h4,map_zero]
  rw [map_nsmul,hback,h2]
  exact (swivel_torsion hr hA hB (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)
    (emb_zero ha') (emb_zero hb') ((ι ℚ).injective.ne hab') (ξ σ) (η σ)).symm

theorem exponent_of_three (hχ : Cuts d χ) (h : TwistRows α β p Y d)
    (h₁ : Cuts α ξ) (h₂ : Cuts (α*(α-β)) η) (h₃ : Cuts (β*p) ζ) (h₄ : Cuts (-(α-β)*Y) δ)
    (hA : ¬ TwistedLift ha hb hab χ ξ η)
    (hC : ¬ TwistedLift ha hb hab χ ζ δ)
    (hAC : ¬ TwistedLift ha hb hab χ (ξ*ζ) (η*δ)) :
    ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0 := by
  apply twist_exponent hχ
  have hd := hχ.ne
  obtain ⟨r,hr,hr₂,hs⟩ := hχ
  have hα : ι ℚ (d*α)=r^2*ι ℚ α := by rw [map_mul,hr₂]
  have hβ : ι ℚ (d*β)=r^2*ι ℚ β := by rw [map_mul,hr₂]
  apply eliminate_rows ha hb hab hd h h₁ h₂ h₃ h₄
  · exact fun hl => hA (unscale_lift ha hb hab hr hs hα hβ (mul_ne_zero hd ha)
      (mul_ne_zero hd hb) (fun e => hab (mul_left_cancel₀ hd e)) hl)
  · exact fun hl => hC (unscale_lift ha hb hab hr hs hα hβ (mul_ne_zero hd ha)
      (mul_ne_zero hd hb) (fun e => hab (mul_left_cancel₀ hd e)) hl)
  · exact fun hl => hAC (unscale_lift ha hb hab hr hs hα hβ (mul_ne_zero hd ha)
      (mul_ne_zero hd hb) (fun e => hab (mul_left_cancel₀ hd e)) hl)

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.swivel_torsion
#print axioms DotsLift.CrossPrime.Triad.actual_law
#print axioms DotsLift.CrossPrime.Triad.unscale_lift
#print axioms DotsLift.CrossPrime.Triad.exponent_of_three
