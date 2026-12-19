import ReciprocalSums.RayClassGroups.Upper

/-!
# The canonical inclusion of cyclic digits into the next modulus
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open scoped Classical

def down (n : ℕ) : Digit (n+1) →* Digit n :=
  (lower n).toAddMonoidHom.toMultiplicative

theorem down_gen (n : ℕ) :
    down n (Multiplicative.ofAdd 1)=Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (map_one (lower n))

theorem down_surj (n : ℕ) : Function.Surjective (down n) := by
  intro x
  refine ⟨Multiplicative.ofAdd (x.toAdd.val:ZMod (2^(n+1))),Multiplicative.toAdd.injective ?_⟩
  change lower n (x.toAdd.val:ZMod (2^(n+1)))=x.toAdd
  rw [map_natCast,ZMod.natCast_zmod_val]

variable {n : ℕ}

theorem lower_double {x y : ZMod (2^(n+1))} (h : lower n x=lower n y) :
    2*x=2*y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast,map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have hh : ((2*a:ℤ) : ZMod (2^(n+1))) = ↑(2*b:ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,←mul_sub,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    exact mul_dvd_mul_left _ h
  simpa only [Int.cast_mul,Int.cast_ofNat] using hh

theorem up_exists (n : ℕ) :
    ∃ D : Digit n →* Digit (n+1), (∀ x, D (down n x)=x^2) ∧
      D (Multiplicative.ofAdd 1)=(Multiplicative.ofAdd 1)^2 := by
  let f := fun x : Digit n =>
    Multiplicative.ofAdd ((2 : ZMod (2^(n+1)))*x.toAdd.val)
  have he (x : Digit (n+1)) : f (down n x)=x^2 := by
    apply Multiplicative.toAdd.injective
    change (2 : ZMod (2^(n+1)))*((lower n x.toAdd).val:ZMod (2^(n+1)))= (2:ℕ) • x.toAdd
    rw [nsmul_eq_mul,Nat.cast_ofNat]
    exact lower_double (by rw [map_natCast,ZMod.natCast_zmod_val])
  let D : Digit n →* Digit (n+1) := {
    toFun := f
    map_one' := by rw [←map_one (down n),he,one_pow]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := down_surj n x
      obtain ⟨b,rfl⟩ := down_surj n y
      rw [←map_mul,he,he,he,mul_pow] }
  exact ⟨D,he,by rw [←down_gen n];exact he _⟩

theorem exponent_odd {b : Digit n} (hn : 0<n) {j : ℕ}
    (h : b^j=Multiplicative.ofAdd 1) : Odd j := by
  have he : (j:ZMod (2^n))*b.toAdd=1 := by
    rw [←nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd h
  let π := ZMod.castHom (dvd_pow_self 2 hn.ne') (ZMod 2)
  have hi := congrArg π he
  rw [map_mul,map_natCast,map_one] at hi
  apply Nat.odd_iff.mpr
  by_contra h'
  rw [show (j:ZMod 2)=0 from (ZMod.natCast_eq_zero_iff j 2).mpr (by omega),zero_mul] at hi
  exact zero_ne_one hi

end ReciprocalSums.RayClassGroups
