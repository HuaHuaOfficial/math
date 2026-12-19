import ResearchSupport.GRHSource.Lib.General.NumberTheory.Valuation

/-! General lemmas of group theory (textbook or folklore).

This file: Tame pair with residually distinct conjugate eigenvalues spans all matrices of a
lattice. -/

open Matrix IsLocalRing Fintype Module Submodule Set End

/-- Let u be an O-lattice for R of rank n, R(γ^q) = R(φ⁻¹γφ), R(γ^{qⁿ}) = R(γ), and ζ ∈ O an
eigenvalue of R(γ) with ζ^{q^i} (i < n) residually distinct. Then u(G) spans all matrices
over O and u(φ^{−n}) is scalar. -/
lemma IsLatticeIn.span_eq_top_of_tame_pair {G n} [Group G] [Fintype n] {γ φ q ℓ} [ThePrime ℓ] {O :
  CoeffRing ℓ} {R} {u : G →* Matrix n n O} {ζ : ↑O} (h : IsLatticeIn R u) (hφ : R γ ^ q =
  R (φ⁻¹ * γ * φ)) (hq : ∀ i < card n,
  ∀ j < card n, i ≠ j → ‖ζ.1 ^ q ^ i - ζ ^ q ^ j‖ = 1) (hζ : (R γ).1.charpoly.IsRoot ζ) (hγ : R (γ ^
  q ^ card n) = R γ) : Submodule.span O (range u) = ⊤ ∧ ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1 := by
  have U {a b} (e : _ = R b) := map_injective (by simp) (h.choose_spec a ▸ e ▸ h.choose_spec b)
  let τ := (toLinAlgEquiv'.toRingHom.comp (residue _).mapMatrix).1.comp u
  have I (j : ℕ) : Function.Injective (τ φ ^ j) := by
    simpa [← map_pow] using (Representation.apply_bijective τ (φ ^ j)).injective
  obtain ⟨v, hv⟩ : ∃ v : n → ResidueField O, HasEigenvector (τ γ) (residue O ζ) v := by
    refine ((hasEigenvalue_iff_isRoot_charpoly (τ γ) _).2 ?_).exists_hasEigenvector
    change (toLin' ((u γ).map (residue O))).charpoly.IsRoot (residue O ζ)
    rw [charpoly_toLin', charpoly_map]
    have hroot : ((u γ).charpoly.map O.1.val).IsRoot (ζ : PadicAlgCl ℓ) := by
      rwa [h.charpoly_eq_map γ] at hζ
    exact Polynomial.IsRoot.map (residue O) (Polynomial.IsRoot.of_map hroot O.1.subtype_injective)
  have S k : R (γ * φ ^ k) = R (φ ^ k * γ ^ q ^ k) := by
    induction k <;> simp_all [pow_succ, pow_mul', ← mul_assoc, inv_inv (R φ) ▸ conj_pow]
  have he (j : ℕ) : HasEigenvector (τ γ) (residue O ζ ^ q ^ j) ((τ φ ^ j) v) := ⟨by simpa [hv.pow_apply] using (congr(.map $(U (S j))
    _ *ᵥ v) : τ _ v = τ _ v), (map_ne_zero_iff _ (I j)).2 hv.2⟩
  specialize S (card n)
  refine (fun H ↦ ⟨eq_top_mono (span_mono (by grind)) H, by simpa [eq_comm,
    smul_one_eq_diagonal] using (centralizer_subset H.ge (Commute.span_left fun _ ⟨_, e⟩ ↦ e ▸ by
    simpa [commute_iff_eq, ← map_mul] using U (by simp_all [← commute_iff_eq, Commute.pow_pow])))⟩)
    (((stdBasis ..).reindex ((equivFin n).prodCongr (equivFin _))).is_basis_iff_det (v := u ∘
    Prod.rec (φ ^ ·.1 * γ ^ ·.1)).2 (.of_map _ _ (((residue _).map_det _).substr (.map detMonoidHom
    (linearIndependent_col_iff_isUnit.1 <| linearIndependent_iff.2 fun c H (a, b) ↦ congrFun
    (eq_zero_of_forall_index_sum_mul_pow_eq_zero ?i fun l ↦ linearIndependent_iff.1
    (eigenvectors_linearIndependent' _ _ ?i _ (he ·)) (∑ k, c ⟨·, k⟩ * _ ^ k.1) (I l ?_) a) b))))).2
  exact .of_lt_imp_ne (by simp_all [← sub_ne_zero, ← map_pow, ← map_sub, O.isUnit_iff_norm_eq_one,
    ne_of_lt])
  simpa [sum_prod_type, Finset.sum_smul, mul_smul, (he l).pow_apply, ← (mul_apply_eq_comp : ∀ (f g : Module.End (ResidueField O) (n → ResidueField O)) (x : n → ResidueField O), (f * g) x = f (g x)) (_ ^ l.1),
    pow_mul_comm _ l] using congr($(((by ext; simpa [τ] using! congr($H (equivFin _ _,
    equivFin _ _)) : ∑ p, c p • τ _ = 0) :)) ((τ φ ^ l.1) v))

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
