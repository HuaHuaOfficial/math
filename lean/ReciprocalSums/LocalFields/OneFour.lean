import ReciprocalSums.LocalFields.OneTwin

/-! Identify the second digit by the genuine rational quartic field.
The first-digit test gives the full generator of every finite
two-group quotient under the same ramification restrictions. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal Subgroup ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

namespace OneSide
variable {δ ω w : ZI} {d : ℕ} [hN : (base δ).Normal]
    (A : OneSide δ ω)

theorem realChar_second (hr : δ^2= -(d:ZI)) (hw : w^2=2+A.z) (x : GI) :
    shave 2 (A.realChar hr x)=1 ↔ x • w=w := by
  have : (base w).Normal := twin_normal A.z_sq hw
  have : Finite (GI ⧸ base w) := Subgroup.quotient_finite_of_isOpen _ (base_open w)
  have hi : A.realSet ⊆ base w := by
    rintro g (⟨_,p,_,ho,h⟩|h)
    · exact twin_odd A.z_sq hw ho h
    rw [show g=A.c from h]
    exact twin_real A.z_sq hw A.involution
  have hp (y : GI ⧸ base w) : y^(2^2:ℕ)=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ y
    rw [←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (twin_exponent A.z_sq hw g)
  have hg := A.real_test.generator (base_open w) hi (power_group hp)
  have hn : Nat.card (GI ⧸ base w)=2^2 := by
    rw [←orderOf_eq_card_of_forall_mem_zpowers hg]
    have h4 := orderOf_dvd_of_pow_eq_one (hp (A.g.val : GI ⧸ base w))
    have h2 : ¬orderOf (A.g.val : GI ⧸ base w)∣2 := by
      intro h
      have he := orderOf_dvd_iff_pow_eq_one.mp h
      have ht : A.g.val^2 ∈ base w := by
        apply (QuotientGroup.eq_one_iff _).mp
        exact (map_pow (QuotientGroup.mk' _) _ _).trans he
      exact G5.RootChar.neg_root_ne (twin_ne A.z_sq hw)
        ((twin_cycle A.z_sq hw A.gz).symm.trans ht)
    obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
    rcases lt_or_eq_of_le hi with hl|hl
    · exact False.elim (h2 (by rw [h];exact pow_dvd_pow 2 (by omega : i≤1)))
    rw [h,hl]
  let e := (zmodMulEquivOfGenerator hg hn).symm
  let C := e.toMonoidHom.comp (QuotientGroup.mk' (base w))
  have hk : base w ≤ C.ker := by
    intro y hy
    change e (y : GI ⧸ base w)=1
    rw [(QuotientGroup.eq_one_iff _).mpr hy,map_one]
  have hh := A.realChar_match hr C (continuous_of_open_subgroup _ (base_open w) hk)
    (fun _ h => hk (hi h)) (zmodMulEquivOfGenerator_symm_apply_generator hg hn)
  rw [show shave 2 (A.realChar hr x)=C x from DFunLike.congr_fun hh x]
  change e (x : GI ⧸ base w)=1 ↔ x ∈ base w
  rw [map_eq_one_iff _ e.injective,QuotientGroup.eq_one_iff]

end OneSide
end ReciprocalSums.OnePlace
