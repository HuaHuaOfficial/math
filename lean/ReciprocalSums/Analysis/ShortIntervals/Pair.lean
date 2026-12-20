import ReciprocalSums.Analysis.ShortIntervals.Progression
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset Module
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def pairTest (T : Test D) (a b : ℕ) : Fin 2 → Test D :=
  ![dil T a, (dil T b).conjugate]
def cross (T : Test D) (a b l h : ℕ) :=
  ∑ n ∈ Ioc l (l+h), seq T (a*n) * star (seq T (b*n))

theorem cross_mean (T : Test D) (a b l h : ℕ) :
    (𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (l:ℤ)+1) (fun _ => h),
      ∏ i, (pairTest T a b i).eval x) = cross T a b l h / (h:ℂ) := by
  rw [box_mean]
  simp only [cross,Fin.prod_univ_two,pairTest,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons,Niltest.eval_conjugate,eval_dil]

def PairFactors (T : Test D) (η : L →ₗ[ℚ] ℚ) (a b h : ℕ) (p B : ℝ) : Prop :=
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  ∃ (e : Basis (Fin (finrank ℚ (Fin 2 → L))) ℚ (Fin 2 → L))
    (ω : Fin (finrank ℚ (Fin 2 → L)) → ℕ)
    (hf : ∀ j, (pi ds).filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})),
    (∀ i j, rationalLogHeight ((pi ds).basis.repr (e i) j) ≤ B) ∧
    ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
    (∀ x, U.eval x = ∏ i, (pairTest T a b i).eval x) ∧
    (pi ds).filtration.ControlledSymbolFactorization e ω hf
      (piFrequency (L:=fun _ : Fin 2 => L) ![η,-η]) (fun _ : Unit => (h:ℝ))
      (U.symbol e ω hf) B

theorem large_pair (r : ℕ) (hs : 2 ≤ r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ}, 2 ≤ p → T.ComplexityLE p → Vert T η →
    ∀ a b l h : ℕ, Real.exp ((p+C)^C) ≤ (h:ℝ) →
    (h:ℝ)*Real.exp (-p) ≤ ‖cross T a b l h‖ → PairFactors T η a b h p ((p+C)^C) := by
  obtain ⟨C,hC,drop⟩ := exists_finite_product_vertical_step_drop.{0,0,0} r hs
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D T η p hp hT hv a b l h hl hm
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  have h0 : 0 ≤ p := by linarith
  have h2 : (Fintype.card (Fin 2):ℝ) ≤ p := by simpa using hp
  have hq : ∀ i, (pairTest T a b i).ComplexityLE p := by
    intro i
    fin_cases i <;> exact hT
  have hw : ∀ i, Vert (pairTest T a b i) (![η,-η] i) := by
    intro i
    fin_cases i
    · exact hv
    · exact (dil T b).conjugate_vertical η hv
  obtain ⟨e,ω,hf,he,goal⟩ := drop (L:=fun _ : Fin 2 => L) ds (pairTest T a b) h0 h2 hq
  refine ⟨e,ω,hf,he,piNiltest ds (pairTest T a b) h0 h2 hq,
    piNiltest_complexity ds (pairTest T a b) h0 h2 hq, piNiltest_eval ds (pairTest T a b) h0 h2 hq,?_⟩
  have hh := (Real.exp_pos _).trans_le hl
  apply goal ![η,-η] hw (fun _ : Unit => (l:ℤ)+1) (fun _ => h)
    (fun _ => by exact_mod_cast hh) (by simp;linarith) (fun _ => hl)
  rw [cross_mean,norm_div,Complex.norm_natCast,le_div_iff₀ hh,mul_comm]
  exact hm
end ReciprocalSums.Analysis.ShortIntervals
