import ReciprocalSums.SimultaneousPrimes.CrossRows
import ReciprocalSums.SimultaneousPrimes.CrossGate
import ReciprocalSums.SimultaneousPrimes.CrossArc
import ReciprocalSums.SimultaneousPrimes.CrossReal

/-! A single integral price per row in the original six directions.  In
particular the class used to read a hot row is not a second sample. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.CrossSieve
noncomputable section
namespace ReciprocalSums.CrossKai
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}

def stretch : ℕ := 8 * sieveExponent

theorem stretch_ge : 8 ≤ stretch := by
  unfold stretch sieveExponent
  omega

def FibreCap (e : ZBasis (𝓞 E)) (S : Finset (𝓞 E)) (c : Ideal (𝓞 E))
    (r : Fin 6 → Plane) (d : Fin 6 → ℕ) (g : Fin 6 → ℤ → Prop)
    (X q : ℕ) (C₁ : ℝ) : Prop :=
  ∀ z : ℕ, 1 < z → z ≤ X → X^(q-2) < z^q →
    semiPeak (normCut e X) z (targetWeight S (block e r (fine d g X)) c) ≤
      C₁ * (X:ℝ)^2 / (Real.log X)^13

namespace NormPlane

def fees (D : Frame 6) (N : NormPlane D.forms e) (i : Fin 6) : ℕ :=
  N.index * G D (some i)

variable {D : Frame 6} (N : NormPlane D.forms e)
variable {x y : ℤ} {Z : ℕ} {g : Fin 6 → ℤ → Prop} {ρ : ℝ}

theorem fees_pos (h : Admissible D) (i : Fin 6) : 0 < N.fees D i :=
  Nat.mul_pos N.index_pos (h.G_pos _)

theorem fee_eq (i : Fin 6) {p : ℕ}
    (hv : V D.forms x y (some i) = (G D (some i) : ℤ)*p) :
    entries e N.rows (N.point x y) i = ((N.fees D i * p:ℕ):ℤ) := by
  rw [entries,N.read,hv,fees,Nat.cast_mul,Nat.cast_mul,mul_assoc]

theorem quoted (h : Admissible D) (hx : InClass D x y)
    (hlarge : ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i)) (i : Fin 6) :
    ∃ p : ℕ, Z < p ∧ V D.forms x y (some i) = (G D (some i):ℤ)*p ∧
      entries e N.rows (N.point x y) i = ((N.fees D i * p:ℕ):ℤ) := by
  obtain ⟨z,hz,-⟩ := h.split_value hx (some i)
  have hg : (0:ℤ) < G D (some i) := by exact_mod_cast h.G_pos (some i)
  have ht : (Z:ℤ) < z := (mul_lt_mul_iff_right₀ hg).mp ((hlarge i).trans_eq hz)
  have he : V D.forms x y (some i) = (G D (some i):ℤ)*z.toNat := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ z),hz]
  exact ⟨z.toNat,by omega,he,N.fee_eq i he⟩

theorem hot_lines (h : Admissible D) (hx : InClass D x y)
    (hlarge : ∀ i, (G D (some i):ℤ)*Z < V D.forms x y (some i))
    (hhot : block e N.rows (atom (N.fees D) g ρ theta) (N.point x y) ≠ 0) (i : Fin 6) :
    ∃ p : ℕ, p.Prime ∧ Z < p ∧ V D.forms x y (some i) = (G D (some i):ℤ)*p := by
  obtain ⟨p,hp,hv,hr⟩ := N.quoted h hx hlarge i
  refine ⟨p,hot_prime (g:=g) (ρ:=ρ) (N.fees_pos h) i p ?_,hp,hv⟩
  rw [← hr]
  intro hzero
  exact hhot (by rw [block,Finset.prod_eq_zero (Finset.mem_univ i) hzero,Complex.ofReal_zero])

end NormPlane

end ReciprocalSums.CrossKai
