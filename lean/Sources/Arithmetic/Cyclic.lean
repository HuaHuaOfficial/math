import AstraControl

/-!
# Cyclic subgroups of a two-primary group with bounded layers

Any finite subset lies in a cyclic subgroup of maximal element order in
that set. A nonzero homomorphism having the earliest nonzero value in the
order filtration has kernel contained in the kernel of every homomorphism.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve
open scoped Classical
variable {S : Type*} [AddCommGroup S]
    (ht : ∀ x : S, ∃ n : ℕ, (2:ℕ)^n • x=0)
    (hb : ∀ n : ℕ, Finite (layer S n) ∧ Nat.card (layer S n) ≤ 2^n)

include ht in
theorem order_pow_two (x : S) : ∃ n : ℕ, addOrderOf x=2^n := by
  obtain ⟨N,hN⟩ := ht x
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr hN)
  exact ⟨n,hn⟩

include hb in
theorem full_layer_of_order {n : ℕ} (x : S) (h : addOrderOf x=2^n) :
    AddSubgroup.zmultiples x=layer S n := by
  have hf := (hb n).1
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr ?_) ?_
  · change (2:ℕ)^n • x=0
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
  rw [Nat.card_zmultiples,h]
  exact (hb n).2

include ht hb

theorem cyclic_of_order_le {x y : S} (h : addOrderOf x ≤ addOrderOf y) :
    x ∈ AddSubgroup.zmultiples y := by
  obtain ⟨n,hn⟩ := order_pow_two ht x
  obtain ⟨m,hm⟩ := order_pow_two ht y
  rw [full_layer_of_order hb y hm]
  change (2:ℕ)^m • x=0
  rw [←addOrderOf_dvd_iff_nsmul_eq_zero,hn]
  rw [hn,hm] at h
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)

theorem cyclic_on_finite_set (s : Finset S) :
    ∃ x : S, ∀ y ∈ s, ∃ z : ℤ, z • x=y := by
  by_cases h : s.Nonempty
  · obtain ⟨x,_,hx⟩ := s.exists_max_image addOrderOf h
    exact ⟨x,fun y hy => AddSubgroup.mem_zmultiples_iff.mp (cyclic_of_order_le ht hb (hx y hy))⟩
  exact ⟨0,fun y hy => False.elim (h ⟨y,hy⟩)⟩

theorem smallest_kernel (V : Type*) [AddCommGroup V] :
    ∃ f : S →+ V, ∀ (g : S →+ V) (y : S), f y=0 → g y=0 := by
  let D (n : ℕ) : Prop := ∃ (x : S) (f : S →+ V), addOrderOf x=n ∧ f x≠0
  by_cases h : ∃ n, D n
  · obtain ⟨x,f,hx,hfx⟩ := Nat.find_spec h
    refine ⟨f,fun g y hy => ?_⟩
    by_contra hgy
    have hle : addOrderOf x ≤ addOrderOf y :=
      hx.trans_le (Nat.find_min' h ⟨y,g,rfl,hgy⟩)
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (cyclic_of_order_le ht hb hle)
    exact hfx (by rw [←hz,map_zsmul,hy,smul_zero])
  refine ⟨0,fun g y _ => ?_⟩
  by_contra hgy
  exact h ⟨_,y,g,rfl,hgy⟩

end AstraSelmer
#print axioms AstraSelmer.cyclic_on_finite_set
#print axioms AstraSelmer.smallest_kernel
