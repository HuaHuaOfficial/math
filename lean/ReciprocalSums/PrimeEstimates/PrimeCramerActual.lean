import ReciprocalSums.PrimeEstimates.PrimeCubeProbability
import ReciprocalSums.PrimeEstimates.PrimeCramerTail

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.CramerCutoff
open ReciprocalSums.Diophantine.CubeDensity
variable {I : Type*} [Fintype I]

/-- The actual normalized zero-hyperplane factor for the selected vertices
over the single modulus p. It is used at prime moduli, but the counting
identity itself holds over each nonzero cyclic modulus. -/
def cubeFactor (s : Finset (I→Bool)) (p : ℕ) : ℝ :=
  if hp : 0<p then
    let _ : NeZero p := ⟨hp.ne'⟩
    let g := (unionCount s (fun v (x : ZMod p × (I→ZMod p)) => eval v x=0):ℝ)/
      (p:ℝ)^(Fintype.card I+1)
    (1-g)/(1-1/(p:ℝ))^s.card
  else 1

theorem cubeFactor_error (s : Finset (I→Bool)) {p : ℕ}
    (hp : 0<p) (hsize : 2*s.card≤p) :
    |cubeFactor s p-1|≤4*(s.card:ℝ)^2/(p:ℝ)^2 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hpu : (1:ℝ)≤p := by exact_mod_cast hp
  have hsz : 2*(s.card:ℝ)≤(p:ℝ) := by exact_mod_cast hsize
  have hu : (s.card:ℝ)*(1/(p:ℝ))≤1/2 := by
    rw [mul_one_div]
    exact (div_le_iff₀ hpR).2 (by linarith)
  have hd := (cube_bad_density (A:=ZMod p) s).2
  simp only [ZMod.card] at hd
  have hv := local_factor_error s.card (u:=1/(p:ℝ))
    (by positivity) ((div_le_iff₀ hpR).2 (by simpa using hpu)) hu
    (by simpa only [mul_one_div,div_pow,one_pow] using hd)
  unfold cubeFactor
  rw [dite_eq_left hp]
  dsimp only
  simpa only [div_pow,one_pow,mul_one_div] using hv

/-- Varying which vertices have reached a given prime is harmless for the
high-prime product, uniformly in every such choice. -/
theorem actual_cutoff_tail (P : Finset ℕ) (v : ℕ→Finset (I→Bool)) {w L T : ℕ}
    (hw : 0<w) (hT : 2*T≤w) (hP : ∀ p∈P, w<p ∧ p≤w+L)
    (hv : ∀ p∈P, (v p).card≤T) :
    |(∏ p∈P,cubeFactor (v p) p)-1|≤Real.exp (4*(T:ℝ)^2/(w:ℝ))-1 := by
  apply cutoff_tail_factor_bound hw P hP (by positivity)
  intro p hp
  have hpr := (hP p hp).1
  have hsz : 2*(v p).card≤p := (Nat.mul_le_mul_left 2 (hv p hp)).trans (hT.trans hpr.le)
  refine (cubeFactor_error (v p) (hw.trans hpr) hsz).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hle : ((v p).card:ℝ)≤(T:ℝ) := by exact_mod_cast hv p hp
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)

end ReciprocalSums.Diophantine.CramerCutoff
