import Mathlib

open scoped NumberTheorySymbols

namespace DotsFiveTerm

/--
Dirichlet plus the period of each Jacobi symbol turns a certified odd, coprime
residue class into a fresh probe prime. Constructing a residue with the prescribed
characters and the good root is a separate lemma.
-/
theorem prime_probe_from_residue (R a M : ℕ) (characters : Finset ℤ)
    (hR : R ≠ 0) (hM : 0 < M) (hc : a.Coprime R) (ha : Odd a) (h2 : 2 ∣ R)
    (hper : ∀ z ∈ characters, 4 * z.natAbs ∣ R) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ M ∧ p ≡ a [MOD R] ∧
      ∀ z ∈ characters, J(z | p) = J(z | a) := by
  obtain ⟨p,hpgt,hprime,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 M) hR hc
  have hp₂ : 2 < p := lt_of_le_of_lt (le_max_left 2 M) hpgt
  have hpM : M < p := lt_of_le_of_lt (le_max_right 2 M) hpgt
  have hodd : Odd p := by
    have hh : p % 2 = a % 2 := hpa.of_dvd h2
    exact Nat.odd_iff.mpr (hh.trans (Nat.odd_iff.mp ha))
  refine ⟨p,hprime,ne_of_gt hp₂,?_,hpa,?_⟩
  · intro hd
    exact (not_le_of_gt hpM) (Nat.le_of_dvd hM hd)
  · intro z hz
    have hpm : p % (4*z.natAbs) = a % (4*z.natAbs) := hpa.of_dvd (hper z hz)
    calc
      J(z | p) = J(z | p % (4*z.natAbs)) := jacobiSym.mod_right z hodd
      _ = J(z | a % (4*z.natAbs)) := by rw [hpm]
      _ = J(z | a) := (jacobiSym.mod_right z ha).symm

/-- If two nonzero roots have nonsquare product, one of their equally scaled
    values is a square. This is an actual finite-field statement. -/
theorem one_scaled_root_square {F : Type*} [Field F] [Fintype F]
    (c u v K : F) (hc : c ≠ 0) (hK : K ≠ 0)
    (hns : ¬ IsSquare K) (h : u*v=K) : IsSquare (c*u) ∨ IsSquare (c*v) := by
  classical
  by_contra! hn
  have hn₀ : u*v ≠ 0 := h.symm ▸ hK
  have hu : u ≠ 0 := (mul_ne_zero_iff.mp hn₀).1
  have hv : v ≠ 0 := (mul_ne_zero_iff.mp hn₀).2
  have ha : quadraticChar F (c*u) = -1 :=
    (quadraticChar_eq_neg_one_iff_not_one (mul_ne_zero hc hu)).2
      (mt (quadraticChar_one_iff_isSquare (mul_ne_zero hc hu)).1 hn.1)
  have hb : quadraticChar F (c*v) = -1 :=
    (quadraticChar_eq_neg_one_iff_not_one (mul_ne_zero hc hv)).2
      (mt (quadraticChar_one_iff_isSquare (mul_ne_zero hc hv)).1 hn.2)
  have hmul : c^2*K = (c*u)*(c*v) := by rw [← h]; ring
  have hq : quadraticChar F K = 1 := by
    calc
      quadraticChar F K = quadraticChar F (c^2*K) := by
        rw [map_mul,quadraticChar_sq_one' hc,one_mul]
      _ = 1 := by rw [hmul,map_mul,ha,hb]; norm_num
  exact hns ((quadraticChar_one_iff_isSquare hK).1 hq)

/-- A square certificate is unaffected by a nonzero square denominator. -/
theorem scaled_root_square_of_product {F : Type*} [Field F]
    (c θ h s : F) (hn : h ≠ 0) (hs : θ*h=s^2) (hc : IsSquare (c*h)) :
    IsSquare (c*θ) := by
  obtain ⟨r,hr⟩ := hc
  refine ⟨r*s/h, ?_⟩
  apply (mul_right_cancel₀ (mul_ne_zero hn hn))
  calc
    c*θ*(h*h) = (c*h)*(θ*h) := by ring
    _ = (r*r)*s^2 := by rw [hr, hs]
    _ = (r*s/h)*(r*s/h)*(h*h) := by field_simp [hn]

/-- The candidate roots attached to a nonzero characteristic discriminant witness. -/
theorem quadratic_probe_roots {F : Type*} [Field F] (K δ : F)
    (h2 : (2:F) ≠ 0) (hs : δ^2 = (K-9)*(K-25)) :
    ∃ (u v : F), u^2-(K-15)*u+K=0 ∧ v^2-(K-15)*v+K=0 ∧ u*v=K := by
  refine ⟨(K-15+δ)/2,(K-15-δ)/2, ?_, ?_, ?_⟩
  · field_simp [h2]; linear_combination hs
  · field_simp [h2]; linear_combination hs
  · field_simp [h2]; linear_combination -hs

end DotsFiveTerm
#print axioms DotsFiveTerm.one_scaled_root_square
#print axioms DotsFiveTerm.scaled_root_square_of_product
#print axioms DotsFiveTerm.quadratic_probe_roots
#print axioms DotsFiveTerm.prime_probe_from_residue
