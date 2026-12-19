import ReciprocalSums.LocalFields.OneLocal
import ReciprocalSums.LocalFields.OneUnramified

/-! The first digit of the one-sided character is identified with
the signed radical, by the same one-element uniqueness test. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical
namespace OneSide
variable {d : ℕ} {a b : ℤ} {δ ω y : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω) (P : PrimaryPair d a b δ ω y)
include P

theorem changes_primary :
    (A.g * adj _ A.c A.g).val • y≠y := by
  have hflip : A.g.val • (y*(A.c • y))= -(y*(A.c • y)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    rw [mul_neg,show (2:ZI)*(A.g.val • (y*(A.c • y)))=A.g.val • (2*(y*(A.c • y))) by
      rw [i_mul A.g.val 2,show A.g.val • (2:ZI)=2 from i_nat _ 2]]
    rcases P.product_sign A.outside A.z_sq with h|h <;> rw [h] <;>
      simp only [smul_neg,i_mul,i_int,A.gz,mul_neg]
  have hs : A.g.val • y=y ∨ A.g.val • y= -y :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←i_pow,P.fixed_sq A.g])
  have hc : A.c⁻¹=A.c := inv_eq_of_mul_eq_one_right (by rw [←sq,A.involution])
  have hcy : A.c • (A.c • y)=y := by rw [←mul_smul,←sq,A.involution,one_smul]
  rw [i_mul] at hflip
  change (A.g.val*(A.c*A.g.val*A.c⁻¹)) • y≠y
  rw [hc,mul_smul,mul_smul,mul_smul]
  have hne := G5.RootChar.neg_root_ne (P.ne_zero A.outside)
  rcases hs with h|h
  · rw [h,←mul_neg] at hflip
    rw [mul_left_cancel₀ (P.ne_zero A.outside) hflip,smul_neg,hcy,smul_neg,h]
    exact hne
  rw [h,neg_mul,neg_inj] at hflip
  rw [mul_left_cancel₀ (P.ne_zero A.outside) hflip,hcy,h]
  exact hne

theorem primary_first (g : base δ) : low (A.ψ g)=1 ↔ g.val • y=y := by
  obtain ⟨φ,hφ,he⟩ := sign_on (z:=y) (base δ).subtype continuous_subtype_val P.fixed_sq
  have hd : ¬d∣2 := fun h => not_le_of_gt
    (show 2<d by have hm := P.mod8;omega) (Nat.le_of_dvd (by decide) h)
  have ht := local_test P.prime hd P.root P.omega (omega_mod2 P.mod8 P.root P.omega)
    A.outside A.involution A.i A.z A.i_sq A.z_sq A.ci A.g A.gz A.gi
  have hh : low.comp A.ψ / φ=1 := by
    apply ht
    · exact ((shave_cont 1).comp A.cont).div' hφ
    · intro u hu
      have h₁ := (he u).mpr (P.unramified A.outside A.z_sq u hu)
      rw [MonoidHom.div_apply,MonoidHom.comp_apply,A.kill _ hu,map_one,h₁,div_one]
    rw [MonoidHom.div_apply,MonoidHom.comp_apply,A.norm,
      show low (Multiplicative.ofAdd 1)=flip from shave_one 1,
      bit_eq (fun h => A.changes_primary P ((he _).mp h)),div_self']
  rw [show low (A.ψ g)=φ g from DFunLike.congr_fun (div_eq_one.mp hh) g]
  exact he g

end OneSide
end ReciprocalSums.OnePlace
