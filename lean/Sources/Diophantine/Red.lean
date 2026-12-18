import DotsRealTorsion

/-! CP212. Specialization at one integral place, restricted to
geometric coordinates integral away from finitely many rational primes.
Use a relation, not a ring homomorphism from characteristic zero fields. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer G5.AstraFrob NumberField
open scoped Classical
variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {x y : AA} {u v : ZMod ℓ}

def Red (ρ : ZI →+* k) (x : AA) (u : ZMod ℓ) : Prop :=
  ∃ (d : ℤ) (a : ZI), (d:k) ≠ 0 ∧
    algebraMap ZI AA a = (d:AA)*x ∧ ρ a = (d:k)*ZMod.castHom (dvd_refl ℓ) k u

theorem Red.nat (ρ : ZI →+* k) (n : ℕ) : Red ρ (n:AA) (n:ZMod ℓ) := by
  exact ⟨1,n,by simp,by simp,by simp⟩

theorem Red.one (ρ : ZI →+* k) : Red ρ 1 (1:ZMod ℓ) := by
  simpa using Red.nat (ℓ:=ℓ) ρ 1

theorem Red.zero (ρ : ZI →+* k) : Red ρ 0 (0:ZMod ℓ) := by
  simpa using Red.nat (ℓ:=ℓ) ρ 0

theorem Red.add (hx : Red ρ x u) (hy : Red ρ y v) : Red ρ (x+y) (u+v) := by
  obtain ⟨d,a,hd,ha,ha'⟩ := hx
  obtain ⟨e,b,he,hb,hb'⟩ := hy
  refine ⟨d*e,e*a+d*b,by rw [Int.cast_mul];exact mul_ne_zero hd he,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_intCast,map_intCast,ha,hb,Int.cast_mul]
    ring
  · rw [map_add,map_mul,map_mul,map_intCast,map_intCast,ha',hb',Int.cast_mul,map_add]
    ring

theorem Red.mul (hx : Red ρ x u) (hy : Red ρ y v) : Red ρ (x*y) (u*v) := by
  obtain ⟨d,a,hd,ha,ha'⟩ := hx
  obtain ⟨e,b,he,hb,hb'⟩ := hy
  refine ⟨d*e,a*b,by rw [Int.cast_mul];exact mul_ne_zero hd he,?_,?_⟩
  · rw [map_mul,ha,hb,Int.cast_mul]
    ring
  · rw [map_mul,ha',hb',Int.cast_mul,map_mul]
    ring

theorem Red.neg (hx : Red ρ x u) : Red ρ (-x) (-u) := by
  obtain ⟨d,a,hd,ha,ha'⟩ := hx
  exact ⟨d,-a,hd,by rw [map_neg,ha,mul_neg],by rw [map_neg,ha',map_neg,mul_neg]⟩

theorem Red.sub (hx : Red ρ x u) (hy : Red ρ y v) : Red ρ (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Red.pow (hx : Red ρ x u) (n : ℕ) : Red ρ (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Red.one ρ
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul hx

variable [Fact ℓ.Prime]

theorem Red.unique (hx : Red ρ x u) (hy : Red ρ x v) : u=v := by
  obtain ⟨d,a,hd,ha,ha'⟩ := hx
  obtain ⟨e,b,he,hb,hb'⟩ := hy
  have hab : e*a=d*b := by
    apply RingOfIntegers.ext
    change algebraMap ZI AA _=algebraMap ZI AA _
    rw [map_mul,map_mul,map_intCast,map_intCast,ha,hb]
    ring
  have hm := congrArg ρ hab
  rw [map_mul,map_mul,map_intCast,map_intCast,ha',hb'] at hm
  apply (ZMod.castHom (dvd_refl ℓ) k).injective
  apply mul_left_cancel₀ (mul_ne_zero hd he)
  linear_combination hm

theorem Red.inv_of_ne (hx : Red ρ x u) (hi : Red ρ x⁻¹ v) (hn : x≠0) :
    u≠0 ∧ Red ρ x⁻¹ u⁻¹ := by
  have h := hx.mul hi
  rw [mul_inv_cancel₀ hn] at h
  have hh := h.unique (Red.one ρ)
  exact ⟨left_ne_zero_of_mul_eq_one hh,by rwa [inv_eq_of_mul_eq_one_right hh]⟩

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.Red.unique
#print axioms DotsCurve.TateImage.Red.inv_of_ne