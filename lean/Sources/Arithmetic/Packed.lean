import AstraTarget

/-! Exact conversion of a bilinear ideal weight to an integer square.
The second coefficient is independent of the first ideal. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
  [Ring.HasFiniteQuotients R] (e : ZBasis R)

def packed (V : Finset (Ideal R)) (β : Ideal R → ℂ) (c d : Ideal R) (p : Plane) :=
  ∑ b ∈ V.filter (fun b => rhs d c b (elem e p)), β b

theorem packed_bound (V : Finset (Ideal R)) (β : Ideal R → ℂ) (hβ : ∀ b ∈ V, ‖β b‖ ≤ 1)
    {c d : Ideal R} (hc : c ≠ 0) (hd : d ≠ 0) :
    OneBound (packed e V β c d) := by
  intro p
  let T := V.filter (fun b => rhs d c b (elem e p))
  by_cases h : T.Nonempty
  · obtain ⟨b,hb⟩ := h
    have he : T = {b} := by
      ext y
      rw [mem_singleton]
      exact ⟨fun hy => rhs_unique hd hc (mem_filter.mp hy).2 (mem_filter.mp hb).2,
        fun hy => hy.symm ▸ hb⟩
    change ‖∑ b ∈ T, β b‖ ≤ 1
    rw [he,sum_singleton]
    exact hβ b (mem_filter.mp hb).1
  · change ‖∑ b ∈ T, β b‖ ≤ 1
    simp [not_nonempty_iff_eq_empty.mp h]

def supported (S : Finset R) (F : R → ℂ) (x : R) := if x ∈ S then F x else 0

variable [Module.Finite ℤ R] [Module.Free ℤ R]
  {j X : ℕ} {a d : Ideal R}

theorem Shell.pack (h : Shell j a) (hd : companion e a = d)
    (S : Finset R) (hS : ∀ x ∈ S, height (coord e x) ≤ X) (F : R → ℂ)
    (c : Ideal R) (V : Finset (Ideal R)) (β : Ideal R → ℂ) :
    (∑ b ∈ V, β b * targetWeight S F c (a*b)) =
      ∑ p ∈ vBox e j X, packed e V β c d p * supported S F (decode e d a p) := by
  simp_rw [h.reindex e hd S hS F c,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [packed,sum_filter,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : rhs d c b (elem e p)
  · simp only [hb,true_and,ite_true,supported]
  · simp [hb]

theorem pack_bilinear (U V : Finset (Ideal R)) (hu : ∀ a ∈ U, Shell j a)
    (hd : ∀ a ∈ U, companion e a = d)
    (α β : Ideal R → ℂ) (S : Finset R) (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (F : R → ℂ) (c : Ideal R) :
    (∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S F c (a*b)) =
      ∑ p ∈ vBox e j X, packed e V β c d p *
        ∑ a ∈ U, α a * supported S F (decode e d a p) := by
  simp_rw [mul_sum]
  rw [sum_comm (s := vBox e j X)]
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum,(hu a ha).pack e (hd a ha) S hS F c V β,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem packed_decode {p : Plane} (ha : a ≠ 0) (hd : companion e a = d)
    {V : Finset (Ideal R)} {β : Ideal R → ℂ} {c : Ideal R} (h : packed e V β c d p ≠ 0) :
    little e a * elem e p = (Ideal.absNorm d:R) * decode e d a p := by
  obtain ⟨b,hb,_⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (decode_spec e ha hd (mem_filter.mp hb).2).1

end AstraMean.Lattice
#check AstraMean.Lattice.pack_bilinear
#check AstraMean.Lattice.packed_decode
#print axioms AstraMean.Lattice.packed_bound
#print axioms AstraMean.Lattice.pack_bilinear
#print axioms AstraMean.Lattice.packed_decode
