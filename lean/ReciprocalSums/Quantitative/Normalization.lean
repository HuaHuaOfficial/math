import ReciprocalSums.SimultaneousPrimes.CrossRows
import ReciprocalSums.Quantitative.RowWeights
import ReciprocalSums.SimultaneousPrimes.CrossArc
import ReciprocalSums.SimultaneousPrimes.CrossReal

/-! A single integral price per row in the original κ directions.  In
particular the class used to read a hot row is not a second sample. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Quantitative.Sieve
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}

def scaleExponent (κ : ℕ) : ℕ := 8 * (sieveExponent κ)

theorem scaleExponent_ge (κ : ℕ) : 8 ≤ scaleExponent κ := by
  unfold scaleExponent sieveExponent
  omega

def SemiprimeCap (e : ZBasis (𝓞 E)) (S : Finset (𝓞 E)) (c : Ideal (𝓞 E))
    (r : Fin κ → Plane) (d : Fin κ → ℕ) (g : Fin κ → ℤ → Prop)
    (X q : ℕ) (C₁ : ℝ) : Prop :=
  ∀ z : ℕ, 1 < z → z ≤ X → X^(q-2) < z^q →
    semiPeak (normCut e X) z (targetWeight S (rowProduct e r (primeWeight d g X)) c) ≤
      C₁ * (X:ℝ)^2 / (Real.log X)^(2*κ+1)

namespace NormPlane

def rowFactors (D : Frame κ) (N : NormPlane D.forms e) (i : Fin κ) : ℕ :=
  N.index * G D (some i)

variable {D : Frame κ} (N : NormPlane D.forms e)
variable {x y : ℤ} {Z : ℕ} {g : Fin κ → ℤ → Prop} {ρ : ℝ}

theorem rowFactors_pos (h : Admissible D) (i : Fin κ) : 0 < N.rowFactors D i :=
  Nat.mul_pos N.index_pos (h.G_pos _)

theorem rowFactor_eq (i : Fin κ) {p : ℕ}
    (hv : V D.forms x y (some i) = (G D (some i) : ℤ)*p) :
    rowEntries e N.rows (N.point x y) i = ((N.rowFactors D i * p:ℕ):ℤ) := by
  rw [rowEntries,N.read,hv,rowFactors,Nat.cast_mul,Nat.cast_mul,mul_assoc]

theorem row_quotient (h : Admissible D) (hx : InClass D x y)
    (hlarge : ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i)) (i : Fin κ) :
    ∃ p : ℕ, Z < p ∧ V D.forms x y (some i) = (G D (some i):ℤ)*p ∧
      rowEntries e N.rows (N.point x y) i = ((N.rowFactors D i * p:ℕ):ℤ) := by
  obtain ⟨z,hz,-⟩ := h.split_value hx (some i)
  have hg : (0:ℤ) < G D (some i) := by exact_mod_cast h.G_pos (some i)
  have ht : (Z:ℤ) < z := (mul_lt_mul_iff_right₀ hg).mp ((hlarge i).trans_eq hz)
  have he : V D.forms x y (some i) = (G D (some i):ℤ)*z.toNat := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ z),hz]
  exact ⟨z.toNat,by omega,he,N.rowFactor_eq i he⟩

theorem prime_rows (h : Admissible D) (hx : InClass D x y)
    (hlarge : ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i))
    (hhot : rowProduct e N.rows (normalizedAtom (N.rowFactors D) g ρ theta) (N.point x y) ≠ 0) (i : Fin κ) :
    ∃ p : ℕ, p.Prime ∧ Z < p ∧ V D.forms x y (some i) = (G D (some i):ℤ)*p := by
  obtain ⟨p,hp,hv,hr⟩ := N.row_quotient h hx hlarge i
  refine ⟨p,row_prime (g:=g) (ρ:=ρ) (N.rowFactors_pos h) i p ?_,hp,hv⟩
  rw [← hr]
  intro hzero
  exact hhot (by rw [rowProduct,Finset.prod_eq_zero (Finset.mem_univ i) hzero,Complex.ofReal_zero])

end NormPlane

end ReciprocalSums.CrossKai
