import AstraOrderClass
import AstraOrderField
import DotsCutField

/-!
# Arithmetic of the field cut out by the companion character
-/
noncomputable section
namespace AstraQuadraticOrder
open NumberField IntermediateField AstraSelmer
open DotsCurve.Center (cutField cutGroup degree_two)
variable {p : ℕ} {χ : Quad ℚ}

theorem cut_nontrivial (hχ : Cuts (-(p:ℚ)) χ) : ∃ σ : Γ ℚ, χ σ≠1 := by
  by_contra! hh
  have h : χ=1 := ContinuousMonoidHom.ext hh
  have hs := (hχ.eq_iff cuts_one).mp h
  rw [div_one] at hs
  have hp := hχ.ne
  have hh : 0 < (p:ℚ) := lt_of_le_of_ne (Nat.cast_nonneg p)
    (fun h => hp (by rw [←h,neg_zero]))
  exact (not_le_of_gt (neg_lt_zero.mpr hh)) hs.nonneg

theorem cut_degree (hχ : Cuts (-(p:ℚ)) χ) : Module.finrank ℚ (cutField χ)=2 := by
  obtain ⟨σ,hσ⟩ := cut_nontrivial hχ
  exact degree_two χ hσ

theorem cut_number_field (hχ : Cuts (-(p:ℚ)) χ) : NumberField (cutField χ) := by
  let : FiniteDimensional ℚ (cutField χ) :=
    FiniteDimensional.of_finrank_pos (by rw [cut_degree hχ];decide)
  exact NumberField.of_module_finite ℚ _

theorem cut_root (hχ : Cuts (-(p:ℚ)) χ) : ∃ a : cutField χ, a^2=-(p:cutField χ) := by
  obtain ⟨a,_,ha,h⟩ := hχ
  have ha' : a ∈ cutField χ := by
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    rw [h,show χ σ=1 from hσ,sign_one,one_mul]
  let x : cutField χ := ⟨a,ha'⟩
  refine ⟨x,?_⟩
  apply (cutField χ).val.injective
  rw [map_pow,map_neg,map_natCast]
  change a^2=-(p:Ω ℚ)
  rw [ha,map_neg,map_natCast]

theorem cut_arithmetic (hp : p.Prime) (hm : p%8=7) (hχ : Cuts (-(p:ℚ)) χ) :
    letI := cut_number_field hχ
    Odd (classNumber (cutField χ)) ∧
    ∀ x : 𝓞 (cutField χ), IsUnit x → x=1 ∨ x= -1 := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨a,ha⟩ := cut_root hχ
  obtain ⟨r,ω,_,hr,hw⟩ := integral_pair (by omega : p%4=3) ha
  exact ⟨class_odd hp hr hw,fun _ => units_pm hp (by omega) hr⟩

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.cut_number_field
#print axioms AstraQuadraticOrder.cut_root
#print axioms AstraQuadraticOrder.cut_arithmetic
