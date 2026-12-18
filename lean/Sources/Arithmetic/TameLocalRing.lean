import AstraCycloResidue
import AstraQuadratic

/-!
# Galois action on the valuation ring of the algebraic closure of ℚ₂

The spectral norm gives a common invariant maximal ideal. In particular,
any integral element whose residue is 0 or 1 has Galois-invariant residue.
-/
noncomputable section
namespace AstraTame
open AstraSelmer IsLocalRing
open scoped NNReal Classical

abbrev V2 := (PadicAlgCl.valued 2).v
abbrev B2 := ↥V2.valuationSubring
abbrev k2 := ResidueField B2
abbrev red2 := residue B2

theorem iso2 (σ : Γ ℚ_[2]) (x : PadicAlgCl 2) : V2 (σ x)=V2 x := by
  apply NNReal.coe_injective
  exact (spectralNorm_eq_of_equiv σ x).symm

def integral2 (σ : Γ ℚ_[2]) : B2 →+* B2 where
  toFun x := ⟨σ x.val,show V2 (σ x.val)≤1 by rw [iso2];exact x.property⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_one' := Subtype.ext (map_one σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)

theorem red2_zero (x : B2) : red2 x=0 ↔ V2 x.val<1 := by
  rw [red2,residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]

theorem red2_char : CharP k2 2 := by
  have h : (2:k2)=0 := by
    rw [←map_ofNat red2]
    apply (red2_zero _).mpr
    change V2 ((2:ℕ):PadicAlgCl 2)<1
    have e : V2 ((2:ℕ):PadicAlgCl 2)=1/((2:ℕ):ℝ≥0) := PadicAlgCl.valuation_p 2
    rw [e]
    norm_num
  apply CharP.mk
  intro n
  have hh : (n:k2)=(n%2:ℕ) := by
    nth_rw 1 [←Nat.mod_add_div n 2]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h,zero_mul,add_zero]
  rw [hh]
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · rw [he,Nat.cast_zero];exact iff_of_true rfl (Nat.dvd_of_mod_eq_zero he)
  rw [he,Nat.cast_one]
  exact iff_of_false one_ne_zero (by omega)

theorem red2_fixed_zero (σ : Γ ℚ_[2]) {x : B2} (h : red2 x=0) :
    red2 (integral2 σ x)=0 := by
  apply (red2_zero _).mpr
  change V2 (σ x.val)<1
  rw [iso2]
  exact (red2_zero _).mp h

theorem red2_fixed (σ : Γ ℚ_[2]) (x : B2) (h : (red2 x)^2=red2 x) :
    red2 (integral2 σ x)=red2 x := by
  have he : red2 x * (red2 x - 1)=0 := by linear_combination h
  rcases mul_eq_zero.mp he with h₀|h₁
  · exact (red2_fixed_zero σ h₀).trans h₀.symm
  have ht := red2_fixed_zero σ (x:=x-1) (by rw [map_sub,map_one,h₁])
  rw [map_sub,map_one,map_sub,map_one] at ht
  exact (sub_eq_zero.mp ht).trans (sub_eq_zero.mp h₁).symm

end AstraTame
#print axioms AstraTame.integral2
#print axioms AstraTame.red2_char
#print axioms AstraTame.red2_fixed
