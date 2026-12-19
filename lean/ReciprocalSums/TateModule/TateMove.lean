import ReciprocalSums.TateModule.TateAvoid
import ReciprocalSums.TateModule.TateFrob

/-! A constraint-preserving change of arbitrary initial Frobenius data.
    No hypothesis on the dyadic determinant of the starting action is used. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped commutatorElement
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)
  (H : Subgroup GI) [H.FiniteIndex]

theorem move_at (σ : GI) (n : ℕ) :
    ∃ δ ∈ Subgroup.derivedSeries H (n+1),
      (J_matrix h (σ*δ.val)).det=(J_matrix h σ).det ∧
      (J_matrix h (σ*δ.val)-1).det≠0 := by
  obtain ⟨δ,hδ,_,hne⟩ := avoid_one (J_rep h H ℚ_[2]) (rep_deep h H ℚ_[2]) n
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
    ((embed ℚ_[2]).mapMatrix (J_matrix h δ.val))-1).det = 0
  rw [← map_mul,← map_mul,← (map_one (embed ℚ_[2]).mapMatrix),← map_sub]
  have e := congrArg (embed ℚ_[2]) ht
  rw [Matrix.det_fin_two,map_sub,map_mul (embed ℚ_[2]),map_mul (embed ℚ_[2]),map_zero] at e
  rw [Matrix.det_fin_two]
  exact e

theorem nonfixed_action {B : Type*} [Group B] (π : H →* B)
    (hb : Group.IsSolvable π.range) (σ : Γ ℚ) :
    ∃ δ : H, π δ=1 ∧ (J_matrix h (σ*δ.val)).det=(J_matrix h σ).det ∧
      (J_matrix h (σ*δ.val)-1).det≠0 := by
  obtain ⟨⟨n,hn⟩⟩ := hb
  obtain ⟨δ,hδ,hd,ht⟩ := move_at h H σ n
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
