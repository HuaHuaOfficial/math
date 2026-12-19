import ReciprocalSums.Analysis.VerticalCharacters.Square
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset
open ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5400

def height (B : ℝ) (n : ℕ) := Real.exp ((max B (n:ℝ)+2)^8)

theorem original_scale {H j k Q : ℕ} {X α : ℝ} (hn : 0 < H/2^j) (hx : 0 ≤ X)
    (h : Close (H/2^j) k Q α (X/(2:ℝ)^(j*k))) :
    Close H k Q α (2^k*X) := by
  obtain ⟨q,hq,hq',p,hp⟩ := adapted hx h
  refine ⟨q,hq,hq',p,hp.trans ?_⟩
  have hh : H ≤ 2*(2^j*(H/2^j)) := by
    have h1 := Nat.mod_lt H (show 0 < 2^j by positivity)
    have h2 := Nat.mod_add_div H (2^j)
    have h3 : 2^j ≤ 2^j*(H/2^j) := Nat.le_mul_of_pos_right _ hn
    omega
  have h1 : 0 < H := Nat.pos_of_div_pos hn
  have h2 : (H:ℝ) ≤ 2*(2^j*((H/2^j:ℕ):ℝ)) := by exact_mod_cast hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 k)
    (by positivity : 0 ≤ (Q:ℝ)*X)).trans_eq ?_
  rw [mul_pow]
  ring

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem gradeII (T : Test D) (η : L →ₗ[ℚ] ℚ) {p B : ℝ} {H : ℕ}
    (hg : GradeII T η p H B) :
    let n := finrank ℚ (Fin 2 → L)
    ∃ (j k m : ℕ) (S : Pairs) (c : Basis (Fin n) ℚ (Fin 2 → L)) (w : Fin n → ℕ)
      (hf : ∀ i, (pairF D).layer i = Submodule.span ℚ (c '' {a | i ≤ w a}))
      (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
      (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m:ℝ) ≤ Real.exp B ∧
      H.sqrt.sqrt + 1 < 2^(j+1) ∧ H.sqrt.sqrt < H/2^j ∧
      (∀ x y, rationalLogHeight ((productFinBasis (fun _ : Fin 2 => D)).repr (c x) y) ≤ B) ∧
      Horizontal ((pairF D).associatedGradedBasis c w hf) w W k ψ ∧
      (∀ i, ∃ z : ℤ, ψ ((pairF D).associatedGradedBasis c w hf i) = (z:ℚ) ∧
        (z.natAbs:ℝ) ≤ height B n) ∧
      ((H:ℝ)/2^j)^2 * Real.exp (-B) ≤ (S.card:ℝ) ∧
      let X := budget m n B (height B n)
      let Q := rate k ⌈Real.exp B⌉₊
      let α := m * amplitude T c w hf ψ (atGrade k) 0
      let β := m * amplitude T c w hf ψ (atGrade k) 1
      Relation S k α β 0 (X/(2:ℝ)^(j*k)) ∧
      (Q ≤ H/2^j → (Q:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1 →
       Close H k Q α (2^k*X) ∧ Close H k Q β (2^k*X)) := by
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  intro n
  obtain ⟨j,S,c,w,hf,m,W,u,_,hj,hn,hs,hd,he,hm,hm',_,_,_,_,hc,hx⟩ := hg
  obtain ⟨k,ψ,hk,hks,hh,hψ,_⟩ := hc
  simp only [Fintype.card_fin] at hψ
  refine ⟨j,k,m,S,c,w,hf,W,ψ,hk,hks,hm,hm',hj,hn,he,hh,hψ,hd,?_⟩
  intro X Q α β
  have hrel : Relation S k α β 0 (X/(2:ℝ)^(j*k)) := by
    unfold X
    have eqn : budget m n B (height B n) = budget m (Fintype.card (Fin n)) B (height B n) := by rw [Fintype.card_fin]
    rw [eqn]
    apply pair_relation T c w hf ψ W hh (hk.trans hks) hψ
    intro z hz
    obtain ⟨U,_,_,ho,_,hu⟩ := hx z hz
    have heq : U.symbol c w hf = pairX T c w hf z := by
      apply NilpotentLieBCHGroup.ext
      change (pairF D).realSymbolOfPolynomial c w hf (fun _ => 1) U.orbit.log =
        (pairF D).realSymbolOfPolynomial c w hf (fun _ => 1) (pairLog T z.1 z.2)
      rw [ho]
      rfl
    rw [← heq]
    exact hu
  refine ⟨hrel,?_⟩
  intro hN ht
  have hS : S ⊆ Ioc 0 (H/2^j) ×ˢ Ioc 0 (H/2^j) := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := hs z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2⟩,
      mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩⟩
  have hx0 : 0 ≤ X := by unfold X budget height; positivity
  obtain ⟨h1,h2⟩ := square_return hk (Nat.ceil_pos.mpr (by positivity)) hN hS
    (square_size hd) (by positivity) ht hrel
  exact ⟨original_scale (Nat.zero_lt_of_lt hn) hx0 h1, original_scale (Nat.zero_lt_of_lt hn) hx0 h2⟩

end ReciprocalSums.Analysis.VerticalCharacters
