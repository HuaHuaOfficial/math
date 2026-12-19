import ReciprocalSums.HigherOrderEstimates.TypeII
import ReciprocalSums.LocalEstimates.Single

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset Filter
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.CorrelationEstimates ReciprocalSums.SynchronizedFactors ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5200


theorem envelope_le {r A t u H : ℕ} (h : 2 ≤ testScale r A H) (htu : t ≤ u) :
    envelope r A t H ≤ envelope r A u H := by
  have htu' : (t:ℝ) ≤ u := by exact_mod_cast htu
  unfold envelope
  have hz : 0 ≤ testScale r A H := by linarith
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ testScale r A H + t)
    (by gcongr : testScale r A H + (t:ℝ) ≤ testScale r A H + (u:ℝ)) t).trans
      (pow_le_pow_right₀ (by linarith) htu)

/-- Both complexity caps in the same raw shell. No relation between c and
ReciprocalSums.Analysis.ShortIntervals.power is assumed. The cap is chosen before H and the actual order. -/
theorem raw_cap (r A c : ℕ) :
    ∃ C : ℕ, ∀ᶠ H : ℕ in atTop,
      let L := loss r A c H
      ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ r →
      (L + (lockedExp k hk : ℝ))^lockedExp k hk ≤ envelope r A C H ∧
      2*L ≤ envelope r A C H := by
  let step := fun k : ℕ => if hk : 2 ≤ k then lockedExp k hk else 0
  let K := (range (r+1)).sup step
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  obtain ⟨C,_,hpoly⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C K)^K + 2 * P)
  refine ⟨C,?_⟩
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2] with H hl
  intro L k hk hkr
  have hb : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have hp : 2 ≤ ReciprocalSums.Analysis.ShortIntervals.power r := (exponent_spec (ReciprocalSums.Analysis.ShortIntervals.vertical_inverse r (by omega))).1
  have hp' : (2:ℝ) ≤ ReciprocalSums.Analysis.ShortIntervals.power r := by exact_mod_cast hp
  have htest : budgetP r A H ≤ testScale r A H := by
    have ht := le_self_pow₀ (by linarith : 1 ≤ budgetP r A H + (ReciprocalSums.Analysis.ShortIntervals.power r:ℝ))
      (show ReciprocalSums.Analysis.ShortIntervals.power r ≠ 0 by omega)
    unfold testScale ReciprocalSums.Analysis.InverseTheorem.loss
    linarith
  have hbound : (L + (K:ℝ))^K + 2*L ≤ envelope r A C H := by
    unfold envelope
    apply le_trans (b := (budgetP r A H + (C:ℝ))^C)
    · simpa [P,L,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using hpoly (budgetP r A H) hb
    · exact pow_le_pow_left₀ (by positivity) (by linarith : budgetP r A H + C ≤ testScale r A H + C) C
  have hK : lockedExp k hk ≤ K := by
    have hs : step k ≤ K := Finset.le_sup (f:=step) (mem_range.mpr (by omega : k < r+1))
    simpa only [step,dif_pos hk] using hs
  have hK' : (lockedExp k hk : ℝ) ≤ K := by exact_mod_cast hK
  have hh : (2:ℝ) ≤ lockedExp k hk := by exact_mod_cast lockedExp_ge k hk
  have hl0 : 0 ≤ L := by unfold L ReciprocalSums.Analysis.InverseTheorem.loss; positivity
  have hB : (L + (lockedExp k hk:ℝ))^lockedExp k hk ≤ (L + (K:ℝ))^K :=
    (pow_le_pow_left₀ (by positivity) (by linarith : L + (lockedExp k hk : ℝ) ≤ L + K)
      (lockedExp k hk)).trans (pow_le_pow_right₀ (by linarith) hK)
  have hleft : 0 ≤ (L + (K:ℝ))^K := by positivity
  exact ⟨by linarith,by linarith⟩

/-- Controlled factorization for an arbitrary noncyclic, full-line test from
the actual ReciprocalSums.Analysis.Recurrence dichotomy. In particular the premise does not require the
test to be a cyclic inverse-theorem output. -/
theorem joint_controlled (r A C : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop,
      let L := loss r A C H
      1 ≤ envelope r A t H ∧
      ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ r →
      ∀ {V : Type} [LieRing V] [LieAlgebra ℚ V] {d : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
        {D : RationalFilteredNilmanifold V k d} (T : Test D)
        (ω : Fin d → ℕ)
        (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
        (η : V →ₗ[ℚ] ℚ),
        T.ComplexityLE L →
        (GradeI T ω hf η H ((L + (lockedExp k hk : ℝ))^lockedExp k hk) ∨
         GradeII T η (2*L+2) H ((L + (lockedExp k hk : ℝ))^lockedExp k hk)) →
        L ≤ envelope r A t H ∧
        D.filtration.ControlledSymbolFactorization D.basis ω hf η
          (fun _ : Unit => (H:ℝ)) (T.symbol D.basis ω hf) (envelope r A t H) := by
  obtain ⟨c,hcap⟩ := raw_cap r A C
  obtain ⟨u,h1⟩ := ReciprocalSums.LocalEstimates.Single.typeI_controlled r A c
  obtain ⟨v,h2⟩ := typeII_controlled r A c
  let t := max c (max u v)
  refine ⟨t,?_⟩
  filter_upwards [hcap,h1,h2,scale_bounds r A t,eventually_ge_atTop 1] with H hbound hI hII hsize hH
  intro L
  have h0 : 1 ≤ envelope r A t H := by
    unfold envelope; exact one_le_pow₀ (by linarith [hsize.1])
  have hpos : ∀ _ : Unit, 0 < (H:ℝ) := fun _ => Nat.cast_pos.mpr hH
  refine ⟨h0,?_⟩
  intro k hk hkr V _ _ d _ _ _ _ D T ω hf η hc hg
  obtain ⟨hB,htwo⟩ := hbound k hk hkr
  have hdim : (d:ℝ) ≤ L := hc.1.1
  have hlow : L ≤ envelope r A c H := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hG := GeometryComplexityLE.mono D hc.1 hlow
  refine ⟨hlow.trans (envelope_le hsize.1 (le_max_left _ _)),?_⟩
  rcases hg with hi|hii
  · exact NilpotentLieFiltration.ControlledSymbolFactorization.mono D.filtration
      D.basis ω hf (hI T ω hf η _ hkr hG hB hi)
      (envelope_le hsize.1 ((le_max_left u v).trans (le_max_right _ _))) hpos
  · have hn : (finrank ℚ (Fin 2 → V):ℝ) ≤ envelope r A c H := by
      letI : FiniteDimensional ℚ V := Module.Finite.of_basis D.basis
      rw [Module.finrank_pi_fintype, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        Module.finrank_eq_card_basis D.basis, Fintype.card_fin]
      push_cast
      linarith
    exact NilpotentLieFiltration.ControlledSymbolFactorization.mono D.filtration
      D.basis ω hf (hII T ω hf η _ _ hkr hG hB hn hii)
      (envelope_le hsize.1 ((le_max_right u v).trans (le_max_right _ _))) hpos

end ReciprocalSums.Diophantine.High
end
