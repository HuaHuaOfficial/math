import ReciprocalSums.Analysis.ShortIntervals.Vertical
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem box_mean (F : (Unit → ℤ) → ℂ) (l h : ℕ) :
    (𝔼 x ∈ translatedIntegerBox (fun _ => (l:ℤ)+1) (fun _ => h), F x) =
    (∑ m ∈ Ioc l (l+h), F (fun _ => m)) / (h:ℂ) := by
  let S := translatedIntegerBox (fun _ : Unit => (l:ℤ)+1) (fun _ => h)
  have eq (G : (Unit → ℤ) → ℂ) : (∑ m ∈ Ioc l (l+h), G (fun _ => m)) = ∑ x ∈ S, G x := by
    refine sum_bij (fun m _ _ => (m:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      rw [show S = _ from rfl,mem_translatedIntegerBox]
      intro i
      have := mem_Ioc.mp hm
      omega
    · intro a _ b _ he
      have h' : (a:ℤ) = b := congrFun he ()
      omega
    · intro x hx
      have h' := (mem_translatedIntegerBox _ _ _).mp hx ()
      refine ⟨(x ()).toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
      funext i
      cases i
      exact Int.toNat_of_nonneg (by omega)
  have hc : (S.card:ℂ) = (h:ℂ) := by
    simpa [Nat.card_Ioc] using (eq (fun _ => 1)).symm
  rw [Finset.expect_eq_sum_div_card,eq F]
  exact congrArg (fun z : ℂ => (∑ x ∈ S, F x)/z) hc

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}
abbrev Test (D : RationalFilteredNilmanifold L s d) := D.Niltest (fun _ : Unit => 1)
def Vert (T : Test D) (η : L →ₗ[ℚ] ℚ) : Prop :=
  ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
    T.observable (z • x) = CircleFourier.character
      ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x
def dil (T : Test D) (a : ℕ) : Test D := T.affinePullback (fun _ _ => a) (fun _ => 0)
def seq (T : Test D) (n : ℕ) : ℂ := T.eval (fun _ => n)
theorem eval_dil (T : Test D) (a n : ℕ) :
    (dil T a).eval (fun _ => n) = seq T (a*n) := by
  rw [dil,Niltest.eval_affinePullback]
  unfold seq
  congr 1
  funext i
  simp [integerAffineMap]

def Factors (T : Test D) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (a h : ℕ) (B : ℝ) : Prop :=
  D.filtration.ControlledSymbolFactorization D.basis ω hF η (fun _ : Unit => (h:ℝ))
    ((dil T a).symbol D.basis ω hF) B

theorem large_dilate {C : ℕ} (hdrop : TranslatedStepDropSpec.{0,0} s C)
    (T : Test D) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) {p : ℝ} (hp : 1 ≤ p)
    (hT : T.ComplexityLE p) (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hv : Vert T η) (a l h : ℕ) (hl : Real.exp ((p + C)^C) ≤ (h:ℝ))
    (hm : (h:ℝ) * Real.exp (-p) ≤ ‖∑ n ∈ Ioc l (l+h), seq T (a*n)‖) :
    Factors T ω hF η a h ((p+C)^C) := by
  have hh : 0 < (h:ℝ) := (Real.exp_pos _).trans_le hl
  apply hdrop D ω hF p (by linarith) (by simpa using hp) (dil T a) hT η hη hv
    (fun _ => (l:ℤ)+1) (fun _ => h) (fun _ => by exact_mod_cast hh) (fun _ => hl)
  rw [box_mean,norm_div,Complex.norm_natCast,le_div_iff₀ hh,mul_comm]
  simpa only [eval_dil] using hm

end ReciprocalSums.Analysis.ShortIntervals
