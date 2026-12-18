import PrimeParityJacobi
open scoped BigOperators

namespace DotsFiveTerm

def signedPrimeSupport (z : ℤ) : Finset ℤ :=
  let P := (oddPrimeSupport z.natAbs).image (fun p : ℕ => (p:ℤ))
  if z < 0 then insert (-1) P else P

theorem predicted_support_product (sgn : ℤ → ℤ) (z : ℤ) :
    (if z<0 then sgn (-1) else 1) * (∏ p ∈ oddPrimeSupport z.natAbs, sgn p)
      = ∏ i ∈ signedPrimeSupport z, sgn i := by
  classical
  have hneg : (-1:ℤ) ∉ (oddPrimeSupport z.natAbs).image (fun p : ℕ => (p:ℤ)) := by
    intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    omega
  have himg :
      (∏ i ∈ (oddPrimeSupport z.natAbs).image (fun p : ℕ => (p:ℤ)), sgn i) =
        ∏ p ∈ oddPrimeSupport z.natAbs, sgn p := by
    rw [Finset.prod_image]; exact Int.ofNat_injective.injOn
  by_cases h : z<0
  · simp only [h,ite_true,signedPrimeSupport,Finset.prod_insert hneg,himg]
  · simp only [h,ite_false,one_mul,signedPrimeSupport,himg]

theorem prime_mem_signed_support (z : ℤ) (hz : z ≠ 0) (p : ℕ) (hp : p.Prime) :
    (p:ℤ) ∈ signedPrimeSupport z ↔ Odd (z.natAbs.factorization p) := by
  classical
  have hn : z.natAbs ≠ 0 := by simpa using hz
  have hneq : (p:ℤ) ≠ -1 := by omega
  have hpI : (p:ℤ) ∈ (oddPrimeSupport z.natAbs).image (fun q : ℕ => (q:ℤ)) ↔
      p ∈ oddPrimeSupport z.natAbs := by
    constructor
    · intro h
      obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp h
      exact Int.ofNat_injective hqp ▸ hq
    · intro h
      exact Finset.mem_image.mpr ⟨p,h,rfl⟩
  have hpre : (p:ℤ) ∈ signedPrimeSupport z ↔ p ∈ oddPrimeSupport z.natAbs := by
    by_cases h : z<0 <;> simp [signedPrimeSupport,h,hneq,hpI]
  rw [hpre]
  change p ∈ z.natAbs.primeFactors.filter (fun q => Odd (z.natAbs.factorization q)) ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    apply (Nat.mem_primeFactors).mpr
    refine ⟨hp,(hp.dvd_iff_one_le_factorization hn).mpr ?_,hn⟩
    obtain ⟨j,hj⟩ := h
    omega

theorem signed_support_nonempty_of_nonsquare (z : ℤ) (hz : z ≠ 0)
    (hn : ¬IsSquare (z:ℚ)) : (signedPrimeSupport z).Nonempty := by
  classical
  by_contra h
  have hnonneg : 0 ≤ z := by
    by_contra! hneg
    exact h ⟨-1,by simp [signedPrimeSupport,hneg]⟩
  have hs : IsSquare z := Int.isSquare_iff_nonneg_even_factorization.mpr
    ⟨hnonneg,fun p hp => by
      have hm : ¬Odd (z.natAbs.factorization p) :=
        fun ho => h ⟨(p:ℤ),(prime_mem_signed_support z hz p hp).2 ho⟩
      exact (Nat.even_or_odd _).resolve_right hm⟩
  obtain ⟨c,hc⟩ := hs
  exact hn ⟨(c:ℚ),by exact_mod_cast hc⟩

end DotsFiveTerm
#print axioms DotsFiveTerm.predicted_support_product
#print axioms DotsFiveTerm.prime_mem_signed_support
#print axioms DotsFiveTerm.signed_support_nonempty_of_nonsquare
