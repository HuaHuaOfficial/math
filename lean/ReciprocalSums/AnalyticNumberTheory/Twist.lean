import ReciprocalSums.FourierAnalysis.CubeCorners
import ReciprocalSums.AnalyticNumberTheory.GridBridge
import ReciprocalSums.AnalyticNumberTheory.U2

open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Literature
noncomputable section
namespace ReciprocalSums.CharacterSums
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

def phase (P : Polynomial ℝ) (x : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (x:ℝ) : ℝ) : ℂ))

def cprod {s : ℕ} (f : ℤ → ℂ) (u : Point s ℤ) :=
  ∏ v : Vertex s, if Odd ((univ.filter (fun i => v i)).card) then
    star (f (eval v u)) else f (eval v u)

theorem cube_twist {s : ℕ} (P : Polynomial ℝ) (hd : P.natDegree < s)
    (f : ℤ → ℂ) (u : Point s ℤ) :
    cprod (fun x => f x * phase P x) u = cprod f u := by
  have he : cprod (phase P) u = 1 := by
    exact ReciprocalSums.CubeCorners.twist s P hd u.1 u.2
  calc
    _ = cprod f u * cprod (phase P) u := by
      unfold cprod
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      split <;> simp [star_mul, mul_comm]
    _ = _ := by rw [he, mul_one]

def twistedMoment (s H : ℕ) (f : ℤ → ℝ) (P : Polynomial ℝ) :=
  (∑ u ∈ valid s H, cprod (fun x => (f x : ℂ) * phase P x) u) /
    ((valid s H).card:ℂ)

theorem twisted_exact (r H : ℕ) (f : ℤ → ℝ) (P : Polynomial ℝ)
    (hd : P.natDegree < r+1) :
    twistedMoment (r+1) H f P =
    ((intervalU r H f ^ (2^(r+1):ℕ) : ℝ) : ℂ) := by
  rw [intervalU_pow, cubeAverage, twistedMoment, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [cube_twist P hd (fun x => (f x:ℂ)) u, cubeProd, Complex.ofReal_prod]
  apply prod_congr rfl
  intro v _
  simp

theorem seven (H Q : ℕ) (P : Polynomial ℝ) (hd : P.natDegree ≤ 6) :
    twistedMoment 7 H (symmetricPrime - rawCramer Q) P =
    ((intervalU 6 H (symmetricPrime - rawCramer Q) ^ (128:ℕ) : ℝ) : ℂ) :=
  twisted_exact 6 H _ P (by omega)

end ReciprocalSums.CharacterSums
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
