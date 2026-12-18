import DotsHorizontalSaturation

/-! CP142. Elementary horizontal division, II. Each sufficiently high
primitive 2-power test may have its own power-of-two denominator.
The tests need only be cofinal. Each new factor consumes one power of
the maximal ideal, and Krull intersection is applied modulo L. -/
namespace DotsCurve.Horizontal
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] {π t L B : R}

namespace Transverse
variable (h : Transverse π t L)
include h

theorem cancel_test {i j : ℕ} (hij : i < j) {x : R}
    (hx : belongs (test t j) L (test t i*x)) : belongs (test t j) L x := by
  obtain ⟨a,b,ha⟩ := hx
  obtain ⟨c,hc⟩ := test_nested t hij
  apply h.satTwo
  exact ⟨x-c*a,-c*b,by linear_combination -x*hc - c*ha⟩

variable [IsLocalRing R]

omit [IsDomain R] in
theorem test_mem (ht : t ∈ maximalIdeal R) (n : ℕ) : test t n ∈ maximalIdeal R := by
  obtain ⟨c,hc⟩ := test_residue h.above t n
  rw [hc]
  exact (maximalIdeal R).add_mem
    (Ideal.pow_mem_of_mem _ ht (2^n) (by positivity))
    ((maximalIdeal R).mul_mem_right c (show π ∈ maximalIdeal R from h.prime.not_isUnit))

theorem absorb (ht : t ∈ maximalIdeal R)
    (hs : ∀ N : ℕ, ∃ n ≥ N, belongs (test t n) L B) (k : ℕ) :
    ∃ Q ∈ maximalIdeal R ^ k, belongs Q L B := by
  induction k generalizing B with
  | zero => exact ⟨1,by simp, B,0,by ring⟩
  | succ k ih =>
    obtain ⟨i,-,a,b,hb⟩ := hs 0
    have h' (N : ℕ) : ∃ n ≥ N, belongs (test t n) L a := by
      obtain ⟨j,hj,c,d,he⟩ := hs (max N (i+1))
      exact ⟨j,by omega,h.cancel_test (i:=i) (by omega) ⟨c,d-b,by linear_combination he - hb⟩⟩
    obtain ⟨Q,hQ,u,v,ha⟩ := ih h'
    refine ⟨Q*test t i,?_,u,b+test t i*v,by linear_combination hb + test t i*ha⟩
    rw [pow_succ]
    exact Ideal.mul_mem_mul hQ (h.test_mem ht i)

theorem divide [IsNoetherianRing R] (ht : t ∈ maximalIdeal R)
    (hs : ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ, belongs (test t n) L (2^k*B)) :
    L ∣ B := by
  have hs' (N : ℕ) : ∃ n ≥ N, belongs (test t n) L B := by
    obtain ⟨n,hn,k,hk⟩ := hs N
    exact ⟨n,hn,h.satTwoPow hk⟩
  let I := Ideal.span ({L} : Set R)
  let M := R ⧸ I
  have hL : Ideal.Quotient.mk I L = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton L))
  have hm : Ideal.Quotient.mk I B ∈
      ⨅ k : ℕ, (maximalIdeal R ^ k) • (⊤ : Submodule R M) := by
    apply (Submodule.mem_iInf _).mpr
    intro k
    obtain ⟨Q,hQ,a,b,he⟩ := h.absorb ht hs' k
    rw [he,map_add,map_mul,map_mul,hL,zero_mul,add_zero]
    change Q • (Ideal.Quotient.mk I a) ∈ _
    exact Submodule.smul_mem_smul hQ (Submodule.mem_top)
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',
    Submodule.mem_bot] at hm
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)

end Transverse
end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.Transverse.cancel_test
#print axioms DotsCurve.Horizontal.Transverse.absorb
#print axioms DotsCurve.Horizontal.Transverse.divide
