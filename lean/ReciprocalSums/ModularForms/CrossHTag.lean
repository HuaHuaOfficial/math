import ReciprocalSums.ModularForms.CrossHRead
import ReciprocalSums.Descent.TubeRoom

/-! The actual local parameter is taken on E(α,β), not on its
Legendre twist.  Rescale the integral logarithm by exactly the same
factor as the local parameter.  No inverse unit bound is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad
open WeierstrassCurve
open ReciprocalSums.Selmer (ι)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {α β:ℚ}

def actualRatio {a b:K₂} : Points a b → K₂
  | .zero => 0
  | .some x y _ => -x/y

def actualPlace (ρ:AA→+*K₂) (α β:ℚ) : Geom α β →+ Points (α:K₂) (β:K₂) :=
  G5.CTSk.pointHom ρ (model_map ρ (show ρ (ι ℚ α)=(α:K₂) from map_ratCast ρ α)
    (show ρ (ι ℚ β)=(β:K₂) from map_ratCast ρ β))

def tag (ρ:AA→+*K₂) (δ:K₂) (P:Geom α β) : K₂ := actualRatio (actualPlace ρ α β P)/δ

theorem relative_scaled {a b u:K₂} (hu:u^2=a) (ha:a≠0) (ha':‖a‖≤1)
    (hm:‖1-b/a‖≤1/4) :
    ∃ L:Points a b →+ K₂, ∀ P, ‖actualRatio P‖≤1 →
      ‖L P-actualRatio P‖ ≤ ‖actualRatio P‖/2 := by
  have hu₀ : u≠0 := fun h => ha (by rw [←hu,h];norm_num)
  have hu₁ : ‖u‖≤1 := by
    have h : ‖u‖^2≤1 := by rwa [←norm_pow,hu]
    nlinarith [norm_nonneg u]
  have h₁ : a=u^2*1 := by rw [hu,mul_one]
  have h₂ : b=u^2*(b/a) := by rw [hu,mul_div_cancel₀ _ ha]
  let T := (reframe hu₀ h₁ h₂).comp (legAs (b/a))
  have hT : Function.Bijective T := (reframe_bijective hu₀ h₁ h₂).comp (legAs_bijective _)
  let e := AddEquiv.ofBijective T hT
  have he (P:ReciprocalSums.EllipticCurves.Points (b/a)) : Tube.ratio P=u*actualRatio (e P) := by
    cases P with
    | zero => change 0=u*0; rw [mul_zero]
    | some x y h =>
      change -x/y=u*(-(u^2*x)/(u^3*y))
      by_cases hy:y=0
      · simp [hy]
      field_simp <;> ring
  obtain ⟨L,hL⟩ := Tube.integral_relative hm
  let G := AddMonoidHom.mk' (fun P:Points a b => L (e.symm P)/u)
    (by intro P Q;rw [map_add,map_add,add_div])
  refine ⟨G,?_⟩
  intro P hP
  have he' : Tube.ratio (e.symm P)=u*actualRatio P := by rw [he,e.apply_symm_apply]
  have hh := hL (e.symm P) (by rw [he',norm_mul];exact mul_le_one₀ hu₁ (norm_nonneg _) hP)
  rw [he',norm_mul] at hh
  change ‖L (e.symm P)/u-actualRatio P‖ ≤ _
  rw [show L (e.symm P)/u-actualRatio P=(L (e.symm P)-u*actualRatio P)/u by
        rw [sub_div,mul_div_cancel_left₀ _ hu₀],
      norm_div,div_le_iff₀ (norm_pos_iff.mpr hu₀)]
  linarith

theorem on_sample (hα:α≠0) (ha:‖(α:ℚ_[2])‖≤1) (hm:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4)
    (ρ:AA→+*K₂) {δ:K₂} (hδ:δ≠0) (hδ₁:‖δ‖≤1) :
    ∃ G:Geom α β →+ K₂, ∀ P:Geom α β, ‖tag ρ δ P‖≤1 → ‖G P-tag ρ δ P‖≤1/2 := by
  have he : ‖algebraMap ℚ_[2] K₂ (1-((β/α:ℚ):ℚ_[2]))‖=‖1-((β/α:ℚ):ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 _
  have hu : ‖algebraMap ℚ_[2] K₂ (α:ℚ_[2])‖=‖(α:ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 _
  rw [map_sub,map_one,map_ratCast] at he
  rw [map_ratCast] at hu
  have he' : ‖1-(β:K₂)/(α:K₂)‖≤1/4 := by rw [←Rat.cast_div,he]; exact hm
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ α) (show 0<2 by decide)
  have hw' : (ρ w)^2=(α:K₂) := by rw [←map_pow,hw];exact map_ratCast ρ α
  obtain ⟨L,hL⟩ := relative_scaled hw' (by exact_mod_cast hα) (hu.trans_le ha) he'
  let G := AddMonoidHom.mk' (fun P:Geom α β => L (actualPlace ρ α β P)/δ)
    (by intro P Q;rw [map_add,map_add,add_div])
  refine ⟨G,fun P ht => ?_⟩
  change ‖L (actualPlace ρ α β P)/δ-actualRatio (actualPlace ρ α β P)/δ‖≤1/2
  rw [tag,norm_div] at ht
  rw [←sub_div,norm_div]
  have hpos := norm_pos_iff.mpr hδ
  rw [div_le_iff₀ hpos] at ht ⊢
  exact (hL _ (ht.trans (by rw [one_mul];exact hδ₁))).trans (by linarith)

end ReciprocalSums.CrossPrime.Triad
