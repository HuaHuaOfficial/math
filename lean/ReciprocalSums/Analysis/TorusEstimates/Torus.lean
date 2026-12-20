import ReciprocalSums.Analysis.ShortIntervals.Counterexample
open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Erdos3.CircleFourier
open scoped Classical TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.Analysis.TorusEstimates
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem residual_iff : ResidualCounting ↔ PlainInput vertical := by
  refine ⟨plain_of_residual_counting,?_⟩
  intro h r hr A
  filter_upwards [h r hr A] with H hh
  intro g hg ho
  obtain ⟨J,t,ht,w,U,V,b,hV,hw,hp,hb⟩ := hh g hg ho
  exact ⟨J,t,ht,w,U,V,b,(fun j => correlations H U V j w),hV,hw,hp,fun _ => le_rfl,hb⟩

def wave (θ : ℝ) (n : ℕ) := character (((n:ℝ)*θ : ℝ) : CircleFourier.Circle)
def mix (θ : ℝ) (N : ℕ) [NeZero N] (x : ZMod N) : ℂ := (1 + wave θ x.val) / 2

theorem vertical_mix {r N : ℕ} [NeZero N] {L : ℝ} (hr : 1 < r)
    (hL : raisedNiltestBudget 12 ≤ L) (θ : ℝ) :
    mix θ N ∈ vertical r N L := by
  let Ψ : (Fin 1 → CircleFourier.Circle) → ℂ := fun v => (1 + character (v 0))/2
  have hΨ (v) : ‖Ψ v‖ ≤ (1 : ℝ≥0) := by
    change ‖(1 + character (v 0))/2‖ ≤ (1:ℝ)
    rw [norm_div,Complex.norm_ofNat]
    have h := norm_add_le (1:ℂ) (character (v 0))
    rw [norm_one,norm_character] at h
    linarith
  have hLip : LipschitzWith characterLipConstant Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hi := (character_lipschitz.dist_le_mul (x 0) (y 0)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) characterLipConstant.coe_nonneg)
    unfold Ψ
    rw [dist_eq_norm,← sub_div,add_sub_add_left_eq_sub,norm_div,Complex.norm_ofNat,← dist_eq_norm]
    linarith [dist_nonneg (x:=character (x 0)) (y:=character (y 0))]
  let T := RationalTorus.affineNiltest 1 0 (fun _ : Unit => fun _ => θ)
    Ψ 1 characterLipConstant hΨ hLip
  have hT : T.ComplexityLE 12 := by
    apply RationalTorus.affineNiltest_complexity 1 0 (fun _ : Unit => fun _ => θ)
      Ψ 1 characterLipConstant hΨ hLip (by norm_num) (by norm_num)
    change Real.log (2 + 1 + 2 * Real.pi) ≤ 12
    linarith [Real.pi_lt_four,Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 1 + 2 * Real.pi)]
  have he (x : ZMod N) : mix θ N x = (T.raiseStep hr.le).evalCyclic N (fun _ => x) := by
    rw [Niltest.raiseStep_evalCyclic]
    simp [T,Ψ,mix,wave,RationalTorus.affineNiltest_evalCyclic]
  let M : NativeCyclicModel r N L (mix θ N) :=
    { L := RationalTorus.Algebra 1, dim := 1,
      model := (RationalTorus.nilmanifold 1).raiseStep hr.le, test := T.raiseStep hr.le,
      norm := le_rfl, complexity := (T.raiseStep_complexity hr.le (by norm_num) hT).mono hL,
      eval := he }
  refine ⟨M,fun _ => 1,0,fun j => RationalTorus.basis_layers 1 j,?_,T.raiseStep_top_vertical hr,?_⟩
  · intro i
    have hl : 0 ≤ L := le_trans (by norm_num [raisedNiltestBudget]) hL
    simpa [rationalLogHeight] using hl
  · intro z _ _
    exact ⟨0,by simp only [realifyFunctional_zero,Int.cast_zero]⟩
end ReciprocalSums.Analysis.TorusEstimates
