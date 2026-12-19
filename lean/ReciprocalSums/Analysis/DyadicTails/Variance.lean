import ReciprocalSums.Analysis.DyadicTails.Grid
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.DyadicTails
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem pythagoras (N : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) :
    (∑ n ∈ s, weight N n * ‖f n - z‖^2) =
      (∑ n ∈ s, weight N n * ‖f n - avg N s f‖^2) +
        mass N s * ‖avg N s f - z‖^2 := by
  let a := avg N s f
  have hc : ∑ n ∈ s, 2 * (((weight N n:ℂ) * (f n - a)) * star (a-z)).re = 0 := by
    rw [←Finset.mul_sum,←Complex.re_sum,←Finset.sum_mul]
    dsimp only [a]
    rw [residual_zero,zero_mul,Complex.zero_re,mul_zero]
  have he (n : ℕ) : weight N n * ‖f n - z‖^2 =
      weight N n * ‖f n - a‖^2 + weight N n * ‖a - z‖^2 +
        2 * (((weight N n:ℂ) * (f n - a)) * star (a-z)).re := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,hc,add_zero,←Finset.sum_mul]
  rfl

theorem Grid.optimal {N V : ℕ} (G : Grid N V) (f u : ℕ → ℂ) (hu : G.ConstantOn u) :
    ∑ n ∈ Ioc V N, weight N n * ‖f n - G.project f n‖^2 ≤
      ∑ n ∈ Ioc V N, weight N n * ‖f n - u n‖^2 := by
  let S := Ioc V N
  have h (n : ℕ) (hn : n ∈ S) : G.key n ∈ S.image G.key := mem_image_of_mem G.key hn
  rw [←sum_fiberwise_of_maps_to h,←sum_fiberwise_of_maps_to h (fun n => weight N n * ‖f n - u n‖^2)]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have ho := pythagoras N (G.cell (G.key x)) f (u x)
  have hle := le_add_of_nonneg_right (a:=∑ n ∈ G.cell (G.key x), weight N n * ‖f n - avg N (G.cell (G.key x)) f‖^2)
    (mul_nonneg (mass_nonneg N (G.cell (G.key x))) (sq_nonneg (‖avg N (G.cell (G.key x)) f - u x‖)))
  refine le_trans ?_ ((hle.trans_eq ho.symm).trans ?_)
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    rw [project,ite_eq_left hn,he]
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    rw [hu x hx n hn he]

end ReciprocalSums.Analysis.DyadicTails
