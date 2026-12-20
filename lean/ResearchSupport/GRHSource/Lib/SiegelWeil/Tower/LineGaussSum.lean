import ResearchSupport.GRHSource.Lib.Weil.MixedModel.EquivariantCoefficients

/-! Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Finite part of isotropic-line term for standard ramified data is a Gauss sum. -/


open Matrix WeilData MeasureTheory SemilocalField Space Splitting Fintype MatMul
variable {E n n' r r' b s s' t t'} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} [Fintype b] (A : W'.Splitting W Unit) (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
attribute [local simp] stdColDatum stdForm adaptedFrame mulVec dotProduct iCoord sum_prod_type
  vecToMat matToVec mul_assoc Matrix.mul_apply

private lemma compact_line_primitive {F : Type} [SemilocalField F]
    (Q : IntegralFrame F r' r Unit) :
  let H (K L : type_of% Q.K) I := ((fromRows 0 K).fromCols (((fromBlocks 1 0 0 I).submatrix id
    σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id
  IsPrimitiveMatrix O (H Q.K Q.L Q.I) := by
  intro H
  use ?_, (H Q.K'ᵀ Q.L'ᵀ Q.I'ᵀ)ᵀ <;> simp [← ext_iff, H, Matrix.one_apply,
    eq_comm, ite_mem, IsIntMatrix, reindex_equiv σ, reindex_equiv σ', by simpa [← ext_iff,
    IsIntMatrix, Matrix.one_apply] using Q.blocks_spec]

private lemma compact_line_expand (X : V'.Splitting V Unit) [IsBaseAdapted A]
    [IsBaseAdapted X] {F : Type} [SemilocalField F] {S : Set (FinPlace E)}
    {π : 𝔸f E →+* F} (rd : ReadsAt S π) (β : Bool) (a : 𝔸 E) (p : Matrix b n F)
    (y : Matrix r n F) (z : (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit → F) :
    let Q := adaptedFrame rd X
    let L := adaptedFrame rd A
    let G : Matrix n' (Unit ⊕ n ⊕ Unit) F := ((fromRows 0 Q.K).fromCols (((fromBlocks 1 0 0 Q.I).submatrix id
      σ.symm).fromCols (fromRows 0 Q.L))).submatrix σ'.symm id
    let R : Matrix (Unit ⊕ n ⊕ Unit) n' F := fromRows L.K' (fromRows L.I' L.L')
    let Y := (p.fromRows y).submatrix σ.symm id
    let D := (tsum_lineTerm A X β).2.choose
    let u := (tsum_lineTerm A X β).2.choose_spec.choose
    let πf (c : 𝔸 E) : F := π c.2
    ((p * L.I').fromRows (vecToMat ((D.frameAt 1 u).map πf *ᵥ
      (πf ∘ (fun i ↦ a * i.isRight.toNat) ⊕ᵥ z ⊕ᵥ matToVec y)))).submatrix σ'.symm id =
      G * (show Matrix (Unit ⊕ n ⊕ Unit) (Unit ⊕ n ⊕ Unit) F from fromBlocks (cond β (π a.2) (z (.inr 0)) • 1) (vecToMat (z ∘ .inl ∘ .inl))
        0 (Y.fromBlocks ((fromRows 0 (vecToMat (z ∘ .inl ∘ .inr))).submatrix σ.symm id)
          0 (cond β (z (.inr 0)) (π a.2) • 1))) * R := by
  intro Q L G R Y D u πf
  have frame := (tsum_lineTerm A X β).2.choose_spec.choose_spec.2.2
  let H : Matrix (b ⊕ r') (Unit ⊕ n ⊕ Unit) F := (fromRows 0 Q.K).fromCols
    (((fromBlocks 1 0 0 Q.I).submatrix id σ.symm).fromCols (fromRows 0 Q.L))
  let T : Matrix (Unit ⊕ n ⊕ Unit) (Unit ⊕ n ⊕ Unit) F :=
    fromBlocks (cond β (π a.2) (z (.inr 0)) • 1) (vecToMat (z ∘ .inl ∘ .inl))
      0 (Y.fromBlocks ((fromRows 0 (vecToMat (z ∘ .inl ∘ .inr))).submatrix σ.symm id)
        0 (cond β (z (.inr 0)) (π a.2) • 1))
  change _ = (H * T * R).submatrix σ'.symm id
  refine congrArg (fun M : Matrix (b ⊕ r') n' F ↦ M.submatrix σ'.symm id) ?_
  simp +zetaDelta [↓frame, Matrix.mul_assoc, Finset.sum_add_distrib,
    fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, fromCols_mul_fromRows, Matrix.add_mul]
  cases β <;> congr with ⟨⟩ <;> simp [Finset.mul_sum, diagonal, mul_add, Finset.sum_add_distrib]
  all_goals grind

/-- For adapted A, X there are units κ_β such that, for tame χ, some γ with |γ|² = vol(ϖO) has:
the term `lineTerm` at x = αa, α = `scaleIdele` E, of the standard datum of s·I′ with
I′ = (`adaptedFrame` r A).I', is κ_β γ χ⁻¹(a)χ(ϖā) times that
of s, and 0 unless a is integral off S̄ and a, ϖā are units at S. -/
lemma exists_lineTerm_localDatum X [IsBaseAdapted A] [IsBaseAdapted X] : ∃ l : _ → ℂˣ,
  ∀ {F} [SemilocalField F] {S π} {χ : MulChar F _} (r : ReadsAt S π) (h : TameLocalChar χ),
  ∃ γ, ‖γ‖ ^ 2 = (Nat.card h.ResidueRing : ℝ)⁻¹ ∧ ∀ s β v x, let a := x * (scaleIdele
    E)⁻¹.1; lineTerm A X β x (localDatum _ V' v (stdRowDatum σ' χ (s * (adaptedFrame r A).I')) r) =
  (l β * γ * ite (idem S.conjClosureᶜ * a.2 ∈ Ô E) (invOnUnits χ (π a.2) / invOnUnits χ
    (π (star a.2) * ϖ.1)) 0) • localDatum W V (lineTermReal A X β a.1 v) (stdRowDatum σ χ s) r := by
  choose e d l using (tsum_lineTerm A X · |>.2.choose_spec.choose_spec)
  use (vacuumFactor <| d ·)
  introv
  let Q := adaptedFrame r X
  let H (K L : type_of% Q.K) I := ((fromRows 0 K).fromCols (((fromBlocks 1 0 0 I).submatrix id
    σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id
  let G := H Q.K Q.L Q.I
  have j := (adaptedFrame r A).spec
  extract_lets P R at j
  obtain ⟨j, j', p, q⟩ := j
  obtain ⟨γ, hγ, Γ⟩ := exists_local_gauss_sum h r.hasIntegralConductor_psi
  have prim : IsPrimitiveMatrix O G := compact_line_primitive σ' σ Q
  have ⟨u, H', u', hu⟩ := prim
  let ε := invOnUnits χ (R * G).det
  have K (T : type_of% (R * G)) : stdColDatum χ 1 (G * T * R) = ε * stdColDatum χ 1 T := by
    simpa [← det_comm' q p, ← Matrix.mul_assoc] using if_ctx_congr
      ⟨(by simpa [← H'.mul_assoc, *] using u'.mul <| ·.mul j),
      (u.mul · |>.mul j')⟩ (invOnUnits_mul (j'.mul u).det_mem ·.det_mem) (by simp)
  use ε * γ, by simp [ε, invOnUnits, h.norm_eq_one, hγ, isPrimitiveMatrix_iff_isIntegralUnit_det.1
                  ((IsPrimitiveMatrix.mul_iff ⟨j', _, j, p⟩).2 prim)]
  introv a
  rw [lineTermReal, e, (by simp [funext_iff, a, Units.smul_def, mul_comm x] : _ ⊕ᵥ _ =
    scaleIdele E • (a * ·.isRight.toNat)), mixedTerm_localDatum r (d β) (stdRowDatum_mem _ _) _ _
    (1 ⊕ᵥ fun _ ↦ ε • invOnUnits χ (π a.2) • invOnUnits χ) fun y
    z ↦ let Y := (s.fromRows y).submatrix σ.symm id; ((congrArg (stdColDatum χ 1) (compact_line_expand A σ' σ X r β a s y z)).trans (K (fromBlocks (cond β
      (π a.2) (z (.inr 0)) • 1) (vecToMat (z ∘ .inl ∘ .inl)) 0 (Y.fromBlocks ((fromRows 0 (vecToMat
      (z ∘ .inl ∘ .inr))).submatrix σ.symm id) 0 (cond β (z (.inr 0)) (π a.2) • 1))))).trans ?_]
  simp [Set.univ_inter, volume_O, Measure.real, Γ, mul_comm (r.ψ _)]; ring_nf; rfl
  have q (h : IsIntMatrix O Y) := h.det_mem
  simp [Y, stdRowDatum, IsIntMatrix, reindex_equiv σ, Unique.forall_iff, prod_ite_zero,
    prod_prod_type, -ite_smul] at q ⊢
  grind [invOnUnits_mul, mul_mem, invOnUnits]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
