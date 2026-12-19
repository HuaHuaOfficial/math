import ReciprocalSums.Analysis.BilinearSums.Native
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.CyclicTransfer
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 2200000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def vertical (s : ℕ) : Family := fun N _ p =>
  {g | ∃ M : NativeCyclicModel s N p g, ∃ (ω : Fin M.dim → ℕ) (η : M.L →ₗ[ℚ] ℚ),
    (∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i})) ∧
    (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ p) ∧
    (∀ z ∈ M.model.filtration.realification.subgroup s, ∀ x,
      M.test.observable (z • x) = CircleFourier.character
        ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * M.test.observable x) ∧
    (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup s →
      z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n)}

theorem vertical_bounded (r : ℕ) : ReciprocalSums.Analysis.BilinearSums.Bounded (vertical r) := by
  intro N _ p g hg x
  obtain ⟨M,_⟩ := hg
  exact nativeCyclicFunctions_norm (show g ∈ nativeCyclicFunctions r N p from ⟨M⟩) x

theorem vertical_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ D : ℕ, 2 ≤ D ∧ Inverse s D (vertical s) := by
  obtain ⟨a,ha,I⟩ := exists_cyclicNativeInverse_positive s hs
  obtain ⟨b,hb,rebase⟩ := exists_controlled_adapted_rebase.{0}
  obtain ⟨c,hc,v⟩ := exists_common_vertical_correlators.{0,0}
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D,hD,cap⟩ := exists_natPolynomial_eval_budget
    ((((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b + Polynomial.C c) ^ c)
  refine ⟨D,hD,?_⟩
  intro N inst p hp f hf hu
  obtain ⟨g,⟨M⟩,hg⟩ := I hp f hf hu
  let t := (p + a)^a
  have hp0 : 0 ≤ p := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨F,H,hH,hle,_,hT,_⟩ := rebase M.model ht M.complexity.1
  let T := F.rebaseNiltest H hH M.test
  let q := (t + b)^b
  have hq : 0 ≤ q := ht.trans hle
  have hm : Real.exp (-q) ≤ ‖𝔼 x, f x * star (T.evalCyclic N (fun _ => x))‖ := by
    have hgg : g = fun x => T.evalCyclic N (fun _ => x) := funext M.eval
    rw [hgg] at hg
    exact (Real.exp_le_exp.mpr (neg_le_neg hle)).trans hg
  obtain ⟨J,S,η,_,hne,_,hη,hS,_,hver,hint,hbig⟩ :=
    v F.model (fun _ : Unit => T) Finset.univ Finset.univ_nonempty hq
      (fun _ _ => hT M.test M.complexity) (fun _ _ => M.norm) (fun _ _ => rfl)
      (fun _ => f) (fun _ _ => hf) (fun _ _ => hm)
  obtain ⟨j,hj⟩ := hne
  have hcost : (q + c)^c ≤ (p + D)^D := by
    simpa [q,t,X,Polynomial.eval₂_pow] using cap p hp0
  let w := fun x : ZMod N => (S j).evalCyclic N (fun _ => x)
  let A : NativeCyclicModel s N ((p+D)^D) w :=
    { L := M.L, dim := Module.finrank ℚ M.L, model := F.model, test := S j,
      norm := (hS j).2.1, complexity := (hS j).2.2.mono hcost, eval := fun _ => rfl }
  exact ⟨w,⟨A,F.weight,η,F.model_layers,fun i => (hη i).trans hcost,hver j,hint⟩,
    (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hbig j hj)⟩

theorem full_vertical (ct : G5.CTSk.Corollary13ii) (hl : ReciprocalSums.Analysis.BilinearSums.LocalInput vertical) :
    ReciprocalSums.IntegerRepresentation.Full := ReciprocalSums.Analysis.BilinearSums.full_local ct vertical vertical_inverse vertical_bounded hl

theorem full_plain_vertical (ct : G5.CTSk.Corollary13ii) (h : ReciprocalSums.Analysis.BilinearSums.PlainInput vertical) :
    ReciprocalSums.IntegerRepresentation.Full := ReciprocalSums.Analysis.BilinearSums.full_plain ct vertical vertical_inverse vertical_bounded h
end ReciprocalSums.Analysis.ShortIntervals
