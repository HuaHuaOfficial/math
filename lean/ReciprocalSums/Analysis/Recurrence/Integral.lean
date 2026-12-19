import ReciprocalSums.Analysis.Recurrence.Grade
open OAI.Erdos3 Module Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.JointRecurrence
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι V : Type*} [Fintype ι] [LieRing V] [LieAlgebra ℚ V]

theorem clear (b : Basis ι ℚ V) (w : ι → ℕ) (W : LieSubalgebra ℚ V)
    {k : ℕ} {χ : V →ₗ[ℚ] ℚ} (hx : Horizontal b w W k χ)
    {B : ℝ} (_hB : 0 ≤ B) (hht : ∀ i, rationalLogHeight (χ (b i)) ≤ B) :
    ∃ ψ : V →ₗ[ℚ] ℚ, Horizontal b w W k ψ ∧
      ∀ i, ∃ z : ℤ, ψ (b i) = (z:ℚ) ∧
        (z.natAbs:ℝ) ≤ Real.exp (((Fintype.card ι:ℝ)+1)*B) := by
  classical
  let q := fun i => χ (b i)
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := prod_pos fun i _ => Rat.den_pos _
  have hd : (D:ℝ) ≤ Real.exp ((Fintype.card ι:ℝ)*B) := by
    unfold D
    rw [Nat.cast_prod,Real.exp_nat_mul]
    refine le_trans (b:=∏ _i : ι, Real.exp B) (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hht i)).2)) ?_
    simp
  refine ⟨(D:ℚ) • χ,?_,?_⟩
  · obtain ⟨⟨i,hi,hn⟩,hl,hp,hw,hbr⟩ := hx
    refine ⟨⟨i,hi,?_⟩,hl,?_,?_,?_⟩
    · exact mul_ne_zero (by positivity : (D:ℚ) ≠ 0) hn
    · intro x; simp [hp]
    · intro x h; simp [hw x h]
    · intro x y; simp [hbr]
  · intro i
    obtain ⟨m,hm⟩ : (q i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    have hm' : (m:ℝ) ≤ (D:ℝ) := by exact_mod_cast
      (show m ≤ D from hm.symm ▸ Nat.le_mul_of_pos_left m (q i).den_pos)
    refine ⟨(m:ℤ)*(q i).num,?_,?_⟩
    · change (D:ℚ)*q i = _
      have he : ((q i).den:ℚ) * q i = ((q i).num:ℚ) := by
        rw [mul_comm,← eq_div_iff (by exact_mod_cast (q i).den_ne_zero)]
        exact (Rat.num_div_den _).symm
      rw [hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm ((q i).den:ℚ),mul_assoc,he]
    · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,add_mul,one_mul,Real.exp_add]
      exact mul_le_mul (hm'.trans hd) ((rationalLogHeight_le_iff _ _).mp (hht i)).1
        (by positivity) (by positivity)

def Character (b : Basis ι ℚ V) (w : ι → ℕ) (W : LieSubalgebra ℚ V) (s : ℕ) (p : ℝ) : Prop :=
  ∃ (k : ℕ) (ψ : V →ₗ[ℚ] ℚ), 1 ≤ k ∧ k ≤ s ∧ Horizontal b w W k ψ ∧
    (∀ i, ∃ z : ℤ, ψ (b i) = (z:ℚ) ∧ (z.natAbs:ℝ) ≤ Real.exp ((p+2)^8)) ∧
    (∀ x y : ℝ ⊗[ℚ] V, realifyFunctional ψ (lieBCH s x y) =
      realifyFunctional ψ x + realifyFunctional ψ y)

theorem character {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (u : ι → F.AssociatedGraded)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    (hg : BasisGradedSubmodule (F.associatedGradedBasis c w hF) w W.toSubmodule)
    {B : ℝ} (hht : ∀ i j, rationalLogHeight ((F.associatedGradedBasis c w hF).repr (u i) j) ≤ B)
    (η : L →ₗ[ℚ] ℚ)
    (hη : ∃ v ∈ F.layer s, η v ≠ 0)
    (hz : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis c w hF) w s x = x →
      F.gradedFrequency c w hF η x = 0) :
    Character (F.associatedGradedBasis c w hF) w W s (max B (Fintype.card ι:ℝ)) := by
  obtain ⟨v,hv,hv'⟩ := hη
  let p := max B (Fintype.card ι:ℝ)
  have hp : (Fintype.card ι:ℝ) ≤ p := le_max_right _ _
  have hp' := (Nat.cast_nonneg _).trans hp
  let b := F.associatedGradedBasis c w hF
  have hproper : ∃ x, x ∉ W := by
    let y : F.layer s := ⟨v,hv⟩
    refine ⟨F.associatedGradedPieceMap s y,fun h => hv' ?_⟩
    have ht := hz _ h (by rw [F.associatedGradedBasis_projection_pieceMap c w hF,ite_eq_left rfl])
    rw [F.gradedFrequency_top_piece] at ht
    exact ht
  obtain ⟨k,χ,hk,hx,hxht⟩ := extract b w (F.adaptedBasis_weight_pos c w hF)
    (F.associatedGradedBasis_homogeneous_brackets c w hF) W hg u hu hp
    (fun i j => (hht i j).trans (le_max_left _ _)) hproper
  obtain ⟨ψ,hψ,hψh⟩ := clear b w W hx (by positivity) hxht
  obtain ⟨i,hi,_⟩ := hψ.1
  have hks : k ≤ s := hi ▸ F.adaptedBasis_weight_le_step c w hF i
  refine ⟨k,ψ,hk,hks,hψ,?_,realifyFunctional_lieBCH ψ hψ.2.2.2.2 (Nat.le_trans hk hks)⟩
  intro a
  obtain ⟨z,hz',hbound⟩ := hψh a
  refine ⟨z,hz',hbound.trans (Real.exp_le_exp.mpr ?_)⟩
  change _ ≤ (p+2)^8
  rw [show (p+2)^8 = (p+2)*(p+2)^7 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ReciprocalSums.JointRecurrence
