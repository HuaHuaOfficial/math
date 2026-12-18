import AstraOneFormula

/-! Continuous finite characters of the quotient. The conductor is
n+2 for order 2^n, including the exact failure one level lower. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

variable {B : Type*} [Group B] [TopologicalSpace B] [T2Space B]
  {n : ℕ} {η : ℤ_[2]ˣ →* Dyadic} {χ : Dyadic →* B}

theorem finite_formula (hc : Continuous χ) (hp : χ (Multiplicative.ofAdd 1)^(2^n:ℕ)=1)
    (y : Dyadic) :
    χ y=χ (Multiplicative.ofAdd 1)^(shave n y).toAdd.val := by
  let a := χ (Multiplicative.ofAdd 1)
  let t (d : Digit n) := a^d.toAdd.val
  have ht : Continuous (t ∘ shave n) := (show Continuous t from
    continuous_of_discreteTopology).comp (shave_cont _)
  have hi : Set.range (fun m : ℕ => Multiplicative.ofAdd (m:ℤ_[2])) ⊆
      {z : Dyadic | χ z=t (shave n z)} := by
    rintro _ ⟨m,rfl⟩
    have he : Multiplicative.ofAdd (m:ℤ_[2])=(Multiplicative.ofAdd (1:ℤ_[2]))^m := by
      apply Multiplicative.toAdd.injective
      change (m:ℤ_[2])=m • (1:ℤ_[2])
      rw [nsmul_eq_mul,mul_one]
    change χ (Multiplicative.ofAdd (m:ℤ_[2]))=a^(digits n (m:ℤ_[2])).val
    rw [he,map_pow,map_natCast,ZMod.val_natCast]
    have ho : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n,by positivity,hp⟩
    exact ho.pow_eq_pow_iff_modEq.mpr ((Nat.mod_modEq m (2^n)).symm.of_dvd
      (orderOf_dvd_of_pow_eq_one hp))
  exact closure_minimal hi (isClosed_eq hc ht) (PadicInt.denseRange_natCast y.toAdd)

theorem finite_kernel (hc : Continuous χ)
    (ho : orderOf (χ (Multiplicative.ofAdd 1))=2^n) (y : Dyadic) :
    χ y=1 ↔ shave n y=1 := by
  have hp : χ (Multiplicative.ofAdd 1)^(2^n:ℕ)=1 := by rw [←ho,pow_orderOf_eq_one]
  rw [finite_formula hc hp,←orderOf_dvd_iff_pow_eq_one,ho]
  constructor
  · intro h
    have he := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
    apply Multiplicative.toAdd.injective
    apply ZMod.val_injective (2^n)
    rw [he]
    exact (ZMod.val_zero).symm
  intro h
  rw [h]
  change (2^n:ℕ)∣(0:ZMod (2^n)).val
  rw [ZMod.val_zero]
  exact dvd_zero _

theorem UnitDirection.finite (h : UnitDirection η) (hc : Continuous χ)
    (ho : orderOf (χ (Multiplicative.ofAdd 1))=2^n) (u : ℤ_[2]ˣ) :
    χ (η u)=1 ↔ digits (n+2) u.val=1 ∨ digits (n+2) u.val= -1 := by
  rw [finite_kernel hc ho,h.2.2]

theorem conductor_step (n : ℕ) :
    ∃ u : ℤ_[2]ˣ, digits (n+2) u.val=1 ∧
      digits (n+1+2) u.val≠1 ∧ digits (n+1+2) u.val≠ -1 := by
  let z := 1+(2:ℤ_[2])^(n+2)
  have hu : digits (n+2) z=1 := by rw [digit_unity];simp [z]
  obtain ⟨u,heu⟩ := unit_digit (lower_unity (by omega : 1≤n+2) hu)
  refine ⟨u,by rwa [heu],?_,?_⟩
  · intro h
    rw [heu,digit_unity] at h
    have hd : (2:ℤ_[2])^(n+2)*2 ∣ 2^(n+2)*1 := by
      simpa only [z,add_sub_cancel_left,show n+1+2=n+2+1 by omega,pow_succ,mul_one] using h
    have ht : (2:ℤ_[2])∣1 :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2:ℤ_[2])≠0))).mp hd
    have hv := (isUnit_of_dvd_unit ht isUnit_one).map (digits 1)
    rw [map_ofNat,show (2:ZMod (2^1))=0 by decide] at hv
    exact not_isUnit_zero hv
  intro h
  rw [heu] at h
  have hv : digits (n+1+2) (-z)=1 := by rw [map_neg,h,neg_neg]
  have hh := lower_unity (by omega : 2≤n+1+2) hv
  rw [map_neg,lower_unity (by omega : 2≤n+2) hu] at hh
  exact (by decide : (-1:ZMod (2^2))≠1) hh

theorem UnitDirection.primitive (h : UnitDirection η) (hc : Continuous χ)
    (ho : orderOf (χ (Multiplicative.ofAdd 1))=2^(n+1)) :
    (∀ u : ℤ_[2]ˣ, digits (n+1+2) u.val=1 → χ (η u)=1) ∧
      ∃ u : ℤ_[2]ˣ, digits (n+2) u.val=1 ∧ χ (η u)≠1 := by
  obtain ⟨u,he,hp,hm⟩ := conductor_step n
  exact ⟨fun v hv => (h.finite hc ho v).mpr (Or.inl hv),u,he,
    fun hv => ((h.finite hc ho u).mp hv).elim hp hm⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.finite_kernel
#print axioms G5.AstraOnePlace.UnitDirection.primitive
