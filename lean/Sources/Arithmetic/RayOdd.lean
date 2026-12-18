import AstraRayReduced

/-!
# Odd normalization of a unit modulo two
-/
set_option autoImplicit false
noncomputable section
namespace AstraRay
open NumberField Ideal
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {θ π : 𝓞 L} {a : ℕ}

theorem odd_exponent (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hπ : (2:𝓞 L)∣π-1) (hθ : θ∣π^a) :
    ∃ e : ℕ, Odd e ∧ (2:𝓞 L)∣θ^e-1 := by
  let B := span {(2:𝓞 L)}
  let f := Ideal.Quotient.mk B
  have hb : B≠⊥ := mt span_singleton_eq_bot.mp (by norm_num)
  let : Finite (𝓞 L ⧸ B) := (absNorm_ne_zero_iff B).mp (by
    rw [Ne,absNorm_eq_zero_iff]
    exact hb)
  have eq (x : 𝓞 L) : f x=1 ↔ (2:𝓞 L)∣x-1 := by
    rw [←map_one f,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have hu : IsUnit (f θ) := by
    have h := map_dvd f hθ
    rw [map_pow,(eq π).mpr hπ,one_pow] at h
    exact isUnit_of_dvd_one h
  obtain ⟨u,hu⟩ := hu
  have hh (i : ℕ) : u^i=1 ↔ (2:𝓞 L)∣θ^i-1 := by
    rw [←eq,map_pow,←hu,←Units.val_pow_eq_pow_val]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  refine ⟨orderOf u,?_,(hh _).mp (pow_orderOf_eq_one _)⟩
  by_contra h
  obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
  have hf := (hh _).mp (pow_orderOf_eq_one u)
  rw [hj,pow_add] at hf
  have ht : (2:𝓞 L)∣(θ^j-1)^2 := by
    rw [show (θ^j-1)^2=θ^j*θ^j-1-2*(θ^j-1) by ring]
    exact dvd_sub hf (dvd_mul_right _ _)
  have hd := orderOf_dvd_of_pow_eq_one ((hh j).mpr (dyadic_radical hun ht))
  have hp : 0<orderOf u := orderOf_pos u
  exact (show j<orderOf u by omega).not_ge (Nat.le_of_dvd (by omega) hd)


theorem invariant_mod_two (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    {x y u : 𝓞 L} (he : u^2*(1+2*y)=1+2*x) : (2:𝓞 L)∣y-x := by
  have hu : (2:𝓞 L)∣(u-1)^2 := by
    refine ⟨x-u^2*y-u+1,?_⟩
    linear_combination he
  obtain ⟨v,hv⟩ := dyadic_radical hun hu
  have hu' : u=1+2*v := by linear_combination hv
  rw [hu'] at he
  refine ⟨-(v+v^2)*(1+2*y),?_⟩
  apply mul_left_cancel₀ (by norm_num : (2:𝓞 L)≠0)
  linear_combination he

end AstraRay
#print axioms AstraRay.odd_exponent
#print axioms AstraRay.invariant_mod_two
