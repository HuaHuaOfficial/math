import ReciprocalSums.TateModule.TateAbsolute

/-! Varying the geometric dyadic trace with a finite-level constraint
    and any additional abelian character on the remaining subgroup. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer
open scoped commutatorElement
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)
  (H : Subgroup (Γ ℚ)) [H.FiniteIndex]

theorem comm_abelian {G B : Type*} [Group G] [CommMonoid B] (π : G →* B)
    (L : Subgroup G) {g : G} (hg : g ∈ ⁅L,L⁆) : π g=1 := by
  have ht : ⁅L,L⁆ ≤ π.ker := Subgroup.commutator_le.mpr
    (fun a _ b _ => comm_id π a b (mul_comm _ _))
  exact ht hg

theorem vary_at (σ : Γ ℚ) (n : ℕ) :
    ∃ δ ∈ Subgroup.derivedSeries H (n+1),
      (J_matrix h (σ*δ.val)).det=(J_matrix h σ).det ∧
      (J_matrix h (σ*δ.val)).trace≠2 := by
  obtain ⟨δ,hδ,_,hne⟩ := change_trace h H ℚ_[2] n
    ((embed ℚ_[2]).mapMatrix (J_matrix h σ))
  let d : H →* ℤ_[2] := {
    toFun := fun x => (J_matrix h x.val).det
    map_one' := by change (J_matrix h 1).det=1;rw [map_one,Matrix.det_one]
    map_mul' := by
      intro x y
      change (J_matrix h (x.val*y.val)).det=_
      rw [map_mul,Matrix.det_mul] }
  have hd : (J_matrix h δ.val).det=1 := comm_abelian d _ hδ
  refine ⟨δ,hδ,?_,?_⟩
  · rw [map_mul,Matrix.det_mul,hd,mul_one]
  intro ht
  apply hne
  change (((embed ℚ_[2]).mapMatrix (J_matrix h σ)) *
    ((embed ℚ_[2]).mapMatrix (J_matrix h δ.val))).trace = 2
  rw [← map_mul,← map_mul,two_trace]
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] at ht
  change embed ℚ_[2] (J_matrix h (σ*δ.val) 0 0)+embed ℚ_[2] (J_matrix h (σ*δ.val) 1 1)=2
  rw [← map_add,ht,map_ofNat]

theorem fixed_action {B : Type*} [Group B] (π : H →* B)
    (hb : Group.IsSolvable π.range) (σ : Γ ℚ) :
    ∃ δ : H, π δ=1 ∧ (J_matrix h (σ*δ.val)).det=(J_matrix h σ).det ∧
      (J_matrix h (σ*δ.val)).trace≠2 := by
  obtain ⟨⟨n,hn⟩⟩ := hb
  obtain ⟨δ,hδ,hd,ht⟩ := vary_at h H σ n
  have hπ : Subgroup.derivedSeries H n ≤ π.ker := by
    intro g hg
    have e := ReciprocalSums.Transfer.derived_map π.rangeRestrict n (Subgroup.mem_map_of_mem _ hg)
    rw [hn,Subgroup.mem_bot] at e
    exact congrArg Subtype.val e
  refine ⟨δ,?_,hd,ht⟩
  have hh : Subgroup.derivedSeries H (n+1) ≤ π.ker :=
    Subgroup.commutator_le.mpr (fun a ha b hb => comm_id π a b (by
      rw [show π a=1 from hπ ha,one_mul,mul_one]))
  exact hh hδ

end ReciprocalSums.TateModule
