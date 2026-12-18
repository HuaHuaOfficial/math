import DotsCTPivot
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Integral relation volume from a single finite quotient

Two elements of Z are distinguished by their vector modulo X^(r+1).
If A kills all these vectors modulo X^(r+1), the binary length
of Z is bounded by the order of det A. No presentation of a
Selmer group, freeness hypothesis, or Smith form is needed here.

The induction uses a single bit of a row over F₂ for each X factor;
the input modulus r is never extended.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace DotsCT.Volume
open AstraTame PowerSeries Matrix
open scoped Classical
variable {J Z : Type} [Fintype J] [DecidableEq J] [Fintype Z]
  {r : ℕ} (A : Matrix J J PS)

theorem first_row (h : constantCoeff A.det=0) :
    ∃ (j : J) (c : J → PS) (b : J → PS),
       c j=1 ∧ ∑ i, c i • A i=(X:PS) • b := by
  rw [RingHom.map_det] at h
  obtain ⟨u,hu,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  have h₁ : u j=1 := (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ hj
  let c : J → PS := fun i => C (u i)
  have hv (k : J) : X ∣ (∑ i, c i • A i) k := by
    apply X_dvd_iff.mpr
    have hd := congrFun he k
    simp only [vecMul,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,Pi.zero_apply] at hd
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,c,constantCoeff_C]
    exact hd
  choose b hb using hv
  exact ⟨j,c,b,by rw [show c j=C (u j) from rfl,h₁,map_one],funext hb⟩

theorem loss (j : J) (c b : J → PS) (hb : ∑ i, c i • A i=(X:PS) • b)
    (v : J → PS) (hv : ∀ i, X^(r+1)∣(A *ᵥ v) i) :
    X^r ∣ (A.updateRow j b *ᵥ v) j := by
  change X^r ∣ A.updateRow j b j ⬝ᵥ v
  rw [Matrix.updateRow_self]
  suffices hs : X^(r+1)∣((X:PS) • b) ⬝ᵥ v by
    rw [smul_dotProduct,smul_eq_mul,pow_succ'] at hs
    exact (mul_dvd_mul_iff_left X_ne_zero).mp hs
  rw [←hb,sum_dotProduct]
  refine Finset.dvd_sum fun i _ => ?_
  rw [smul_dotProduct,smul_eq_mul]
  exact dvd_mul_of_dvd_right (hv i) _

theorem leading (v : Z → J → PS) (hc : 1 < Fintype.card Z)
    (hi : ∀ x y, (∀ j, X^(r+1)∣(v x-v y) j) → x=y)
    (h : ∀ x y j, X^(r+1)∣(A *ᵥ (v x-v y)) j) :
    constantCoeff A.det=0 := by
  by_contra hn
  have ha : IsUnit A.det := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp hc
  refine hxy (hi x y (fun j => ?_))
  have he : A⁻¹ *ᵥ (A *ᵥ (v x-v y))=v x-v y := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ha,Matrix.one_mulVec]
  rw [←he]
  rw [mulVec_apply_eq_sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h x y k) _

theorem determinant (e : ℕ) (v : Z → J → PS) (hc : 2^e ≤ Fintype.card Z)
    (hi : ∀ x y, (∀ j, X^(r+1)∣(v x-v y) j) → x=y)
    (h : ∀ x y j, X^(r+1)∣(A *ᵥ (v x-v y)) j) :
    X^e∣A.det := by
  induction e generalizing Z A with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ e ih =>
    rw [pow_succ'] at hc
    obtain ⟨j,c,b,hj,hb⟩ := first_row A
      (leading A v (by have : 0 < (2:ℕ)^e := Nat.two_pow_pos e; omega) hi h)
    let B := A.updateRow j b
    have hd : A.det=X*B.det := by
      have hx := Matrix.det_updateRow_sum A j c
      rw [hb,hj,one_smul,Matrix.det_updateRow_smul] at hx
      exact hx.symm
    let w (z : Z) := coeff r ((B *ᵥ v z) j)
    obtain ⟨t,ht⟩ := Fintype.exists_le_card_fiber_of_mul_le_card w (n:=2^e)
      (by rw [ZMod.card];exact hc)
    let K : Finset Z := Finset.univ.filter (fun z => w z=t)
    have hk : 2^e ≤ Fintype.card (↥K) := by rw [Fintype.card_coe]; exact ht
    rw [hd,pow_succ']
    refine mul_dvd_mul_left X (ih B (fun z : ↥K => v z) hk
      (fun x y h => Subtype.ext (hi x y h)) ?_)
    intro x y i
    by_cases he : i=j
    · subst i
      apply X_pow_dvd_iff.mpr
      intro k hkr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkr) with hlt|rfl
      · exact X_pow_dvd_iff.mp (loss A j c b hb _ (h x y)) k hlt
      have heq : w x=w y := (Finset.mem_filter.mp x.prop).2.trans
        (Finset.mem_filter.mp y.prop).2.symm
      rw [Matrix.mulVec_sub,Pi.sub_apply,map_sub]
      exact sub_eq_zero.mpr heq
    change X^(r+1) ∣ A.updateRow j b i ⬝ᵥ (v x-v y)
    rw [Matrix.updateRow_ne he]
    exact h x y i

end DotsCT.Volume
#print axioms DotsCT.Volume.first_row
#print axioms DotsCT.Volume.loss
#print axioms DotsCT.Volume.leading
#print axioms DotsCT.Volume.determinant
end