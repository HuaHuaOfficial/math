import ReciprocalSums.GowersNorms.Cutoff
import ReciprocalSums.Arithmetic.Physical

/-! Actual prime sets at two cutoffs, with the same zero extension to the
integers and the same profile normalization used by the bilinear theorem. -/
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.CramerModel

variable {r H Q w D X : ℕ}

def model (z : ℕ) := cramer z.primesLE
def diff (Q w : ℕ) (x : ℤ) := model Q x - model w x
def positive (f : ℤ → ℝ) (x : ℤ) : ℂ := if 1 ≤ x then f x else 0

theorem smaller_primes (hw : w ≤ Q) : small Q.primesLE w = w.primesLE := by
  ext p
  simp only [small,mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hw,h.2⟩,h.1⟩⟩

theorem vertex_card (r : ℕ) : (univ : Finset (Vertex r)).card = 2^r := by
  simp [Vertex]

theorem positive_clip (H : ℕ) (f : ℤ → ℝ) :
    clip H (positive f) = realWeight (ReciprocalSums.MeanValues.Cube.restrict H f) := by
  funext x
  by_cases hx : 1 ≤ x
  · have he : x.natAbs ≤ H ↔ x ≤ (H:ℤ) := by omega
    by_cases h : x ≤ (H:ℤ) <;>
      simp [clip,positive,realWeight,ReciprocalSums.MeanValues.Cube.restrict,hx,he,h]
  · simp [clip,positive,realWeight,ReciprocalSums.MeanValues.Cube.restrict,hx]

theorem integer_diff (r m : ℕ) (hw : 2*2^(r+1) ≤ w) (hQ : w ≤ Q)
    (hH : (r+3)*Q^(2*m+1) ≤ H) :
    integerMoment H r (clip H (positive (diff Q w))) ≤
      finiteCost (r+1) H Q (2^(r+1)) m w := by
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) (hw.trans hQ)
  have hs := signed_interval (w:=w) (univ : Finset (Vertex (r+1))) univ_nonempty m hq
    (by rw [vertex_card]; exact hw)
    (P:=Q.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2)
    (fun _ h => (Nat.mem_primesLE.mp h).1) hH
  rw [vertex_card,smaller_primes hQ] at hs
  rw [positive_clip,moment_valid le_rfl]
  exact (le_abs_self _).trans hs

theorem profile_diff (D X r m : ℕ) (hw : 2*2^(r+1) ≤ w) (hQ : w ≤ Q)
    (hH : (r+3)*Q^(2*m+1) ≤ 2*D*X) :
    profileMoment D X r (positive (diff Q w)) ≤
      finiteCost (r+1) (2*D*X) Q (2^(r+1)) m w / (X:ℝ)^(r+2) := by
  exact div_le_div_of_nonneg_right (integer_diff r m hw hQ hH) (by positivity)

end ReciprocalSums.CramerModel
