import Mathlib

/-! Residue field algebra for the involution test. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField Polynomial
open scoped Classical

theorem agree_additive {A k : Type*} [CommRing A] [Field k]
    (f g h : A →+* k) (hs : ∀ x, h x = f x ∨ h x = g x) :
    (∀ x, h x = f x) ∨ (∀ x, h x = g x) := by
  by_contra! he
  obtain ⟨⟨x,hx⟩,y,hy⟩ := he
  have hgy := (hs y).resolve_right hy
  have hfx := (hs x).resolve_left hx
  rcases hs (x+y) with h|h
  · rw [map_add,map_add,hgy] at h
    exact hx (add_right_cancel h)
  · rw [map_add,map_add,hfx] at h
    exact hy (add_left_cancel h)

variable {k : Type*} [Field k] {p : ℕ}

theorem frob_alternatives {A : Type*} [CommRing A] [Fact p.Prime] [CharP k p]
    (f g : A →+* k)
    (ha : ∀ x, (f x + g x)^p = f x + g x)
    (hm : ∀ x, (f x * g x)^p = f x * g x) :
    (∀ x, (f x)^p = f x) ∨ (∀ x, (f x)^p = g x) := by
  apply agree_additive f g ((frobenius k p).comp f)
  intro x
  change (f x)^p = f x ∨ (f x)^p = g x
  have a := ha x
  have m := hm x
  rw [add_pow_char] at a
  rw [mul_pow] at m
  have he : ((f x)^p - f x) * ((f x)^p - g x) = 0 := by
    linear_combination (f x)^p * a - m
  simpa only [mul_eq_zero,sub_eq_zero] using he

theorem card_of_fixed [Fintype k] (hp : p.Prime) [CharP k p]
    (h : ∀ x : k, x^p = x) : Fintype.card k = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (Finset.univ : Finset k).val ⊆ (X^p - X : k[X]).roots := by
    intro x _
    rw [mem_roots (X_pow_sub_X_ne_zero hp.one_lt)]
    simp [Polynomial.IsRoot, h]
  have h2 := card_le_degree_of_subset_roots h1
  rw [Finset.card_univ,natDegree_X_pow_sub_X hp.one_lt] at h2
  let e := ZMod.castHom (dvd_refl p) k
  have h3 := Fintype.card_le_of_injective e e.injective
  rw [ZMod.card] at h3
  exact le_antisymm h2 h3

theorem prime_card_ker_ext {A : Type*} [CommRing A] [Fintype k]
    (hp : p.Prime) (hc : Fintype.card k = p)
    {f g : A →+* k} (h : RingHom.ker f = RingHom.ker g) : f = g := by
  have : Fact p.Prime := ⟨hp⟩
  let e := ZMod.ringEquivOfPrime k hp hc
  ext x
  obtain ⟨z,hz⟩ := e.surjective (f x)
  have hm : f x = (z.val : k) := by
    rw [← hz, ← map_natCast e z.val, ZMod.natCast_zmod_val]
  have ht : x - (z.val : A) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,map_natCast,hm,sub_self]
  rw [h,RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at ht
  exact hm.trans ht.symm

end G5.AstraFrob
#print axioms G5.AstraFrob.frob_alternatives
#print axioms G5.AstraFrob.card_of_fixed
#print axioms G5.AstraFrob.prime_card_ker_ext

