import DotsHorizontalSaturation

/-! CP150. The universal primitive test polynomial. This is
(1+X)^(2^n)+1, with generator 1+X of exact order 2^(n+1).
Distinguished needs only residue characteristic two; no irreducibility
claim is made over a ramified base. -/
noncomputable section
namespace DotsCurve.Horizontal
open Polynomial IsLocalRing

variable (O : Type*) [CommRing O]
def shift (n : ℕ) : Polynomial O := test Polynomial.X n
theorem shift_coe (n : ℕ) :
    (shift O n : PowerSeries O) = test PowerSeries.X n := by
  simp [shift,test]

variable [IsDomain O]

theorem shift_degree (n : ℕ) : (shift O n).natDegree = 2^n := by
  rw [shift,test,natDegree_add_one,natDegree_pow,add_comm (1:Polynomial O)]
  simp

theorem shift_monic (n : ℕ) : (shift O n).Monic := by
  have h : (1+(X:Polynomial O)).Monic := by
    simpa [add_comm] using monic_X_add_C (1:O)
  apply (h.pow (2^n)).add_of_left
  rw [degree_one,degree_eq_natDegree (h.pow (2^n)).ne_zero,
    natDegree_pow,add_comm (1:Polynomial O)]
  simp

theorem shift_pos (n : ℕ) : 0 < (shift O n).degree := by
  rw [degree_eq_natDegree (shift_monic O n).ne_zero,shift_degree]
  positivity

theorem distinguished [IsLocalRing O] (h₂ : (2:O) ∈ maximalIdeal O) (n : ℕ) :
    (shift O n).IsDistinguishedAt (maximalIdeal O) := by
  refine ⟨⟨fun {i} hi => ?_⟩,shift_monic O n⟩
  rw [shift_degree] at hi
  obtain ⟨c,hc⟩ := test_residue (dvd_refl (2:Polynomial O)) X n
  have hmap : (shift O n).map (residue O) = X^(2^n) := by
    have h2 : (2:ResidueField O) = 0 := by
      simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h₂
    have h2P : (2:Polynomial (ResidueField O)) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg Polynomial.C h2
    rw [shift,hc,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_ofNat,h2P,zero_mul,add_zero]
  rw [←residue_eq_zero_iff,←coeff_map,hmap,coeff_X_pow]
  simp [hi.ne]

abbrev RootRing (n : ℕ) := AdjoinRoot (shift O n)
def character (n : ℕ) : RootRing O n := 1 + AdjoinRoot.root (shift O n)

omit [IsDomain O] in
theorem half_period (n : ℕ) : character O n ^ (2^n) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.mk_self (f:=shift O n)
  change AdjoinRoot.mk (shift O n) ((1+X)^(2^n)+1) = 0 at h
  rw [map_add,map_pow,map_add,map_one] at h
  exact h

theorem character_primitive [CharZero O] (n : ℕ) :
    IsPrimitiveRoot (character O n) (2^(n+1)) := by
  have h₂ : (2 : RootRing O n) ≠ 0 := by
    intro h
    apply (show (2:O) ≠ 0 by norm_num)
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (shift_monic O n) (shift_pos O n)
    rw [map_ofNat,map_zero]
    exact h
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow
  · rw [half_period]
    intro he
    apply h₂
    linear_combination -he
  rw [pow_succ,pow_mul,half_period]
  ring

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.distinguished
#print axioms DotsCurve.Horizontal.character_primitive
