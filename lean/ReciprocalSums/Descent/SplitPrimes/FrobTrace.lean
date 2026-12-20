import ReciprocalSums.Diophantine.FrobEquation
import ReciprocalSums.Diophantine.GeometricReduction
import ReciprocalSums.DescentCohomology.CTPivot

/-! Same-model integral trace comparison. A good Frobenius action on
the Tate module satisfies the polynomial obtained by counting points.
The elementary norm estimate suffices even without identifying the
determinant character everywhere. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.TraceLift
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.TateImage
open Filter
open scoped Classical Topology

section Coordinates
variable {X : Type} [AddCommGroup X] (U : Axes X)
    {A B : Mat} {f g : X →+ X} {x y : ℕ → X} {a b c d : ℤ_[2]}

private theorem plus (h:Rep U x a b) (k:Rep U y c d) :
    Rep U (fun n => x n + y n) (a+c) (b+d) := by
  intro n
  obtain ⟨i,j,hi,hj,hu⟩ := h n
  obtain ⟨r,s,hr,hs,hv⟩ := k n
  exact ⟨i+r,j+s, by rw [map_add,hi,hr,Int.cast_add],
    by rw [map_add,hj,hs,Int.cast_add], by rw [combine_add,hu,hv]⟩

private theorem scale (h:Rep U x a b) (k:ℤ) :
    Rep U (fun n => k • x n) (k*a) (k*b) := by
  intro n
  obtain ⟨i,j,hi,hj,hu⟩ := h n
  exact ⟨k*i,k*j, by rw [map_mul,map_intCast,hi,Int.cast_mul],
    by rw [map_mul,map_intCast,hj,Int.cast_mul],by rw [combine_mul,hu]⟩

private theorem column (k j:ℤ) {v:ℕ→X} {e f:ℤ_[2]}
    (hx:Rep U x a b) (hy:Rep U y c d) (hv:Rep U v e f)
    (he:∀n,x n+k • y n=j • v n) :
    a+k*c=j*e ∧ b+k*d=j*f := by
  have hi := plus U hx (scale U hy k)
  rw [show (fun n => x n + k • y n)=(fun n => j • v n) from funext he] at hi
  exact rep_unique U hi (scale U hv j)

theorem matrix_eq (h:Describes U f A) (k j:ℤ)
    (he:∀ (n:ℕ) (x:X), (2^n:ℕ) • x=0 → f (f x)+k • x=j • f x) :
    A*A+(k:ℤ_[2]) • (1:Mat)=(j:ℤ_[2]) • A := by
  have sq:=matrix_comp U h h
  have hi:=matrix_id U
  have hT (P:ReciprocalSums.TateModule.Tower X) (n:ℕ) : (2^n:ℕ) • P.point n=0 := by
    rw [←Nat.cast_smul_eq_nsmul ℤ,show ((2^n:ℕ):ℤ)=(2:ℤ)^n by simp,kill]
  obtain ⟨ha,hb⟩ := column U k j sq.1 hi.1 h.1 (fun n => he n _ (hT U.P n))
  obtain ⟨hc,hd⟩ := column U k j sq.2 hi.2 h.2 (fun n => he n _ (hT U.Q n))
  apply Matrix.ext
  intro i t
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases t <;> assumption

theorem discrepancy {u v:ℤ_[2]} (h:A*A+u • (1:Mat)=v • A) (hi:A*B=1) :
    ‖v-A.trace‖ ≤ ‖u-A.det‖ := by
  have hh:A*A+A.det • (1:Mat)=A.trace • A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have hm:(v-A.trace) • A=(u-A.det) • (1:Mat) := by
    rw [sub_smul,sub_smul,←h,←hh]
    abel
  have he:=congrArg (fun T:Mat=>T*B) hm
  rw [smul_mul_assoc,smul_mul_assoc,hi,one_mul] at he
  have hr:=congrArg (fun T:Mat=>T 0 0) he
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hr
  rw [hr,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

end Coordinates

variable {K ℓ:ℕ} {m ε:ℚ} {γ:Γ ℚ} (s:Sample K ε m)

section Prime
variable [Fact ℓ.Prime]

include s in
theorem geometric (hf:AbsoluteFrob ℓ γ) (h₂:2<ℓ) (hb:modelBound m<ℓ)
    (n:ℕ) (x:Geom m) (hx:(2^n:ℕ) • x=0) :
    rho m γ (rho m γ x)+(ℓ:ℤ) • x=pointTrace m ℓ • rho m γ x := by
  obtain ⟨k,hk,hchar,halg,ρ,hr⟩ := Good.choose_place hf
  have hd := (hr.model s.gates.1.ne' s.gates.2.1.ne hb).2
  obtain ⟨F,hF⟩ := Good.reduce s (max_lt_iff.mp hb).1 hd hr
  rw [←sub_eq_zero]
  apply hF.special.inj_tors n
  · have h₁ : (2^n:ℕ) • rho m γ x=0 := by rw [←map_nsmul,hx,map_zero]
    have h₂' : (2^n:ℕ) • rho m γ (rho m γ x)=0 := by rw [←map_nsmul,h₁,map_zero]
    rw [smul_sub,smul_add,h₂',smul_comm (2^n:ℕ) (ℓ:ℤ),hx,smul_zero,
        smul_comm (2^n:ℕ) (pointTrace m ℓ),h₁,smul_zero,add_zero,sub_zero]
  change F (act m γ (act m γ x)+(ℓ:ℤ) • x-pointTrace m ℓ • act m γ x)=0
  rw [map_sub,map_add,map_zsmul,map_zsmul,hF.frobenius,hF.frobenius,sub_eq_zero,
    natCast_zsmul]
  exact FrobProof.counted m h₂ (Good.good_fiber k hd) (F x)

theorem good_trace (hf:AbsoluteFrob ℓ γ) (h₂:2<ℓ) (hb:modelBound m<ℓ) :
    ‖(pointTrace m ℓ:ℤ_[2])-(J_matrix s γ).trace‖ ≤ ‖(ℓ:ℤ_[2])-(J_matrix s γ).det‖ := by
  obtain ⟨U,_⟩ := E_axes s
  obtain ⟨hd,ht⟩ := isogeny_invariants s U γ
  rw [←ht,←hd]
  have hh := matrix_eq U (matrix_spec U (rho m) γ) ℓ (pointTrace m ℓ) (geometric s hf h₂ hb)
  rw [Int.cast_natCast] at hh
  exact discrepancy hh (B:=matrix U (rho m) γ⁻¹) (by rw [←map_mul,mul_inv_cancel,map_one])

end Prime

theorem limit {I : Type} {L:Filter I} {p:I→ℕ} [∀i,Fact (p i).Prime]
    {g:I→Γ ℚ} {τ:Γ ℚ} (hp:Tendsto p L atTop)
    (hr:∀ n,∀ᶠ i in L,p i≡1 [MOD (2^n)])
    (hf:∀ᶠ i in L,AbsoluteFrob (p i) (g i))
    (hg:Tendsto (fun i=>J_matrix s (g i)) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1) :
    Tendsto (fun i=>(pointTrace m (p i):ℤ_[2])) L (𝓝 (J_matrix s τ).trace) := by
  have ht:Tendsto (fun i=>(J_matrix s (g i)).trace) L (𝓝 (J_matrix s τ).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp hg
  have hv:Tendsto (fun i=>(J_matrix s (g i)).det) L (𝓝 1) := by
    rw [←hd]
    exact (continuous_id.matrix_det.tendsto _).comp hg
  have hm := ((ReciprocalSums.DescentCohomology.Turn.prime hr).sub hv).norm
  rw [sub_self,norm_zero] at hm
  have he:Tendsto (fun i=>(pointTrace m (p i):ℤ_[2])-(J_matrix s (g i)).trace) L (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hm
    filter_upwards [hf,hp.eventually (eventually_gt_atTop 2),
      hp.eventually (eventually_gt_atTop (modelBound m))] with i hhi hi hb
    exact good_trace s hhi hi hb
  simpa only [sub_add_cancel,zero_add] using he.add ht

end ReciprocalSums.EllipticCurves.Center.Receiver.TraceLift
