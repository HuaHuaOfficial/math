import ReciprocalSums.Analysis.Factorization.WitnessTransfer

/-! Use the exact ReciprocalSums.Analysis.Recurrence consumer rather than assuming that its loss exponent
equals ReciprocalSums.Analysis.ShortIntervals.power. The quantified majorant covers the actual synchronized
bound and both dimensions. No estimate for the final correlation is asserted. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset Filter
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.CorrelationEstimates ReciprocalSums.SynchronizedFactors ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.LocalEstimates
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5200
set_option linter.style.haveILetI false
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-- A single exponent works before H, the step and model are chosen. -/
theorem native_envelope (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, ∀ᶠ H : ℕ in atTop,
      let L := loss r A (exponent r (reducedVertical r)) H
      ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ r →
      ∀ (g : ZMod (6*H+1) → ℂ) (M : NativeCyclicModel k (6*H+1) L g),
      (L + (lockedExp k hk : ℝ))^lockedExp k hk ≤ envelope r A C H ∧
      (M.dim:ℝ) ≤ envelope r A C H ∧
      (finrank ℚ (Fin 2 → M.L) : ℝ) ≤ envelope r A C H := by
  let c := exponent r (reducedVertical r)
  let step := fun k : ℕ => if hk : 2 ≤ k then lockedExp k hk else 0
  let K := (range (r+1)).sup step
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  obtain ⟨C,_,hpoly⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C K)^K + 2 * P)
  refine ⟨C,?_⟩
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2] with H hl
  intro L k hk hkr g M
  have hb : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have hp : 2 ≤ ReciprocalSums.Analysis.ShortIntervals.power r := (exponent_spec (ReciprocalSums.Analysis.ShortIntervals.vertical_inverse r (ReciprocalSums.Analysis.BilinearSums.need_pos hr))).1
  have hp' : (2:ℝ) ≤ ReciprocalSums.Analysis.ShortIntervals.power r := by exact_mod_cast hp
  have htest : budgetP r A H ≤ testScale r A H := by
    have ht := le_self_pow₀ (by linarith : 1 ≤ budgetP r A H + (ReciprocalSums.Analysis.ShortIntervals.power r:ℝ))
      (show ReciprocalSums.Analysis.ShortIntervals.power r ≠ 0 by omega)
    unfold testScale ReciprocalSums.Analysis.InverseTheorem.loss
    linarith
  have hbound : (L + (K:ℝ))^K + 2*L ≤ envelope r A C H := by
    unfold envelope
    apply le_trans (b := (budgetP r A H + (C:ℝ))^C)
    · simpa [P,L,c,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using hpoly (budgetP r A H) hb
    · exact pow_le_pow_left₀ (by positivity) (by linarith : budgetP r A H + C ≤ testScale r A H + C) C
  have hK : lockedExp k hk ≤ K := by
    have hs : step k ≤ K := Finset.le_sup (f:=step) (mem_range.mpr (by omega : k < r+1))
    simpa only [step,dif_pos hk] using hs
  have hK' : (lockedExp k hk : ℝ) ≤ K := by exact_mod_cast hK
  have hh : (2:ℝ) ≤ lockedExp k hk := by exact_mod_cast lockedExp_ge k hk
  have hdim : (M.dim:ℝ) ≤ L := M.complexity.1.1
  have hl0 : 0 ≤ L := (Nat.cast_nonneg _).trans hdim
  have hB : (L + (lockedExp k hk:ℝ))^lockedExp k hk ≤ (L + (K:ℝ))^K :=
    (pow_le_pow_left₀ (by positivity) (by linarith : L + (lockedExp k hk : ℝ) ≤ L + K)
      (lockedExp k hk)).trans (pow_le_pow_right₀ (by linarith) hK)
  have hdimEq : finrank ℚ (Fin 2 → M.L) = 2 * M.dim := by
    letI : FiniteDimensional ℚ M.L := Module.Finite.of_basis M.model.basis
    rw [Module.finrank_pi_fintype, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_eq_card_basis M.model.basis, Fintype.card_fin]
  have hleft : 0 ≤ (L + (K:ℝ))^K := by positivity
  refine ⟨by linarith,by linarith,?_⟩
  rw [hdimEq]
  push_cast
  linarith

section
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def KernelI (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (H : ℕ) (B : ℝ) : Prop :=
    ∃ i k m : ℕ, 1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      i ≤ Nat.log 2 H.sqrt ∧
      let X := budget m d B (height B d)
      let Q := rate k ⌈2*Real.exp B⌉₊
      ReciprocalSums.FactorizationKernel.HasKernelFactorization ω hω T H (((Q^k:ℕ):ℝ)*X) (Q^k*m*⌈height B d⌉₊)

def BundleII (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H : ℕ) : Prop :=
    let n := finrank ℚ (Fin 2 → L)
    ∃ (j k m : ℕ) (S : Pairs) (c : Basis (Fin n) ℚ (Fin 2 → L)) (w : Fin n → ℕ)
      (hf : ∀ i, (pairF D).layer i = Submodule.span ℚ (c '' {a | i ≤ w a}))
      (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
      (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
      (r : ℕ) (χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      H.sqrt.sqrt + 1 < 2^(j+1) ∧ H.sqrt.sqrt < H/2^j ∧
      (∀ x y, rationalLogHeight ((productFinBasis (fun _ : Fin 2 => D)).repr (c x) y) ≤ B) ∧
      Horizontal ((pairF D).associatedGradedBasis c w hf) w W k ψ ∧
      BasisGradedSubmodule ((pairF D).associatedGradedBasis c w hf) w W.toSubmodule ∧
      (∃ u : Fin n → (pairF D).AssociatedGraded, Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
        ∀ i l, rationalLogHeight (((pairF D).associatedGradedBasis c w hf).repr (u i) l) ≤ B) ∧
      (∀ x ∈ W, basisGradeProjection ((pairF D).associatedGradedBasis c w hf) w s x = x →
        (pairF D).gradedFrequency c w hf (piFrequency (L := fun _ : Fin 2 => L) ![η,-η]) x = 0) ∧
      Rows ((pairF D).associatedGradedBasis c w hf) W.toSubmodule χ (height B n) ∧
      (∀ z ∈ S, (pairF D).SymbolFactorizationIn c w hf (fun _ : Unit => (2:ℝ)^j)
        (pairX T c w hf z) B m W) ∧
      ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ) ∧
      Retained T η p B H j m S c w hf W ∧
      let X := budget m n B (height B n)
      let Q := rate k ⌈Real.exp B⌉₊
      let α := fun i => m * amplitude T c w hf (χ i) (atGrade k) 0
      let β := fun i => m * amplitude T c w hf (χ i) (atGrade k) 1
      (∃ (i : Fin r) (t : Fin 2) (l : Fin d), ω l = k ∧
        ReciprocalSums.FactorizationKernel.slice ω hω c w hf (χ i) k t (D.filtration.associatedGradedBasis D.basis ω hω l) ≠ 0) ∧
      (∀ i, Relation S k (α i) (β i) 0 (X/(2:ℝ)^(j*k))) ∧
      (∃ q : ℕ, 0 < q ∧ q ≤ Q^(r*2) ∧
          ∀ i, ∀ v ∈ ({α i, β i} : Finset ℝ), ∃ a : ℤ,
            |(q:ℝ)*v-a| ≤ (Q:ℝ)^(r*2+1)*(2^k*X)/(H:ℝ)^k)

/-- Forget extra output without choosing a different set of pairs. -/
theorem bundle_locked (T : Test D) (ω : Fin d → ℕ)
    (hω : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H : ℕ) (h : BundleII T ω hω η p B H) :
    LockedTypeII T η p H B := by
  obtain ⟨j,k,m,S,c,w,hf,W,ψ,r,χ,_,_,hm,hm',hj,hn,he,_,hgW,⟨u,hu,hht⟩,htop,_,_,hd,
    ⟨hjlog,hs,hx⟩,_⟩ := h
  exact ⟨j,S,c,w,hf,m,W,u,hjlog,hj,hn,hs,hd,he,hm,hm',hu,hgW,hht,htop,hx⟩
end

/-- Same model, same loss, same cutoff, same signal and same readout as
    GradeRemaining. Type I retains the original vertical restriction;
    Type II retains the original products on the very same set of pairs. -/
def NativeRemaining : Prop :=
  let C := fun r => exponent r (reducedVertical r)
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (k : ℕ) (hk2 : 2 ≤ k), k ≤ r →
      ∀ (g : ZMod (6 * H + 1) → ℂ)
        (M : NativeCyclicModel k (6 * H + 1) (loss r A (C r) H) g)
        (ω : Fin M.dim → ℕ)
        (hf : ∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i}))
        (η : M.L →ₗ[ℚ] ℚ),
        (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ loss r A (C r) H) →
        Vert M.test η →
        (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup k →
          z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
        (∃ x ∈ M.model.filtration.layer k, η x ≠ 0) →
        Oscillates H (loss r A (C r) H) g →
        (let B := (loss r A (C r) H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2
         (GradeI M.test ω hf η H B ∧ KernelI M.test ω hf H B) ∨
           BundleII M.test ω hf η (2 * loss r A (C r) H + 2) B H) →
        ‖pair H (against g)‖ < cost r A (C r) H / 2

theorem to_grade (h : NativeRemaining) : ReciprocalSums.JointRecurrence.GradeRemaining := by
  intro r hr A
  obtain ⟨C,hcap⟩ := native_envelope r A hr
  filter_upwards [h r hr A, hcap, ReciprocalSums.Analysis.Factorization.typeI r A C, typeII_keep r A C] with H hh hbound hI hII
  intro k hk hkr g M ω hf η hη hv hint hne ho hg
  obtain ⟨hB,hd,hd'⟩ := hbound k hk hkr g M
  apply hh k hk hkr g M ω hf η hη hv hint hne ho
  rcases hg with hi | hii
  · exact Or.inl ⟨hi,hI M.test ω hf η _ hkr hB hd hi⟩
  · exact Or.inr (hII M.test ω hf η _ _ hkr hB hd' hii)

theorem of_grade (h : ReciprocalSums.JointRecurrence.GradeRemaining) : NativeRemaining := by
  intro r hr A
  filter_upwards [h r hr A] with H hh
  intro k hk hkr g M ω hf η hη hv hint hne ho hg
  apply hh k hk hkr g M ω hf η hη hv hint hne ho
  rcases hg with hi | hii
  · exact Or.inl hi.1
  · exact Or.inr (ReciprocalSums.JointRecurrence.from_II M.test η hne (bundle_locked M.test ω hf η _ _ _ hii))

theorem native_iff_grade : NativeRemaining ↔ ReciprocalSums.JointRecurrence.GradeRemaining :=
  ⟨to_grade,of_grade⟩

theorem full (geo : ReciprocalSums.RecurrenceGap.PatchGap) (an : NativeRemaining) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.ReturnTimes.full geo (Or.inr (to_grade an))

end ReciprocalSums.LocalEstimates
end
