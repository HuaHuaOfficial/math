import DotsSheetDivision

/-! CP145. Divisibility in the genuine 2-inverted cyclotomic test
algebra, as opposed to assuming a pre-cleared integral congruence.
This does not assume a field realization or irreducibility of Pₙ. -/
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries

section
variable {R : Type*} [CommRing R]
abbrev testIdeal (P : R) := Ideal.span ({P} : Set R)
abbrev testRing (P : R) := R ⧸ testIdeal P
abbrev testRational (P : R) := Localization.Away (2 : testRing P)
def testMap (P : R) : R →+* testRational P :=
  (algebraMap (testRing P) (testRational P)).comp (Ideal.Quotient.mk (testIdeal P))

theorem clear_test {P L B : R} (h : testMap P L ∣ testMap P B) :
    ∃ k : ℕ, belongs P L (2^k*B) := by
  let q := Ideal.Quotient.mk (testIdeal P)
  let α := algebraMap (testRing P) (testRational P)
  obtain ⟨u,hu⟩ := h
  change α (q B) = α (q L) * u at hu
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (2:testRing P) u
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : α ((2:testRing P)^n * q B) = α (q L * q b) := by
    rw [map_mul,map_pow,hu,mul_comm (α 2 ^ n),mul_assoc,map_mul,hy]
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (2 : testRing P) he
  have hz : q (2^(m+n)*B - L*(2^m*b)) = 0 := by
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_ofNat,sub_eq_zero,
      pow_add,mul_assoc,hm]
    ring
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact ⟨m+n,a,2^m*b,by linear_combination ha⟩

end

variable {O : Type*} [CommRing O]

def HighTests (L B : Sheet O) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, testMap (test X n) L ∣ testMap (test X n) B

theorem integral_division [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (h₂ : (2:O) ∈ maximalIdeal O) {L B : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HighTests L B) : L ∣ B := by
  apply sheet_division h₂ hL
  intro N
  obtain ⟨n,hn,h⟩ := hB N
  exact ⟨n,hn,clear_test h⟩

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.clear_test
#print axioms DotsCurve.Horizontal.integral_division
