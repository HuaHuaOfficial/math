import ReciprocalSums.PrimeSelection.CrossPMod
import ReciprocalSums.Frobenius.InertiaSequence

/-! The real two-axis family supplies its own determinant avoidance.
Two squares in the commutator preserve the chosen quartic signs. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open NumberField ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage Filter
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open scoped Classical Pointwise commutatorElement Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

private def U₄ : T := !![1,4;0,1]
private def L₄ : T := !![1,0;4,1]

private theorem escape_line (A : T) (ha : A.det≠0)
    (h : ∀ X Y : T, Near 2 X → X.det=1 → Near 2 Y → Y.det=1 →
      (A * X^2 * Y^2 - 1).det=0) : False := by
  have hu : Near 2 U₄ := by
    refine ⟨!![0,1;0,0],?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U₄,Matrix.one_apply,smul_eq_mul]
  have hl : Near 2 L₄ := by
    refine ⟨!![0,0;1,0],?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L₄,Matrix.one_apply,smul_eq_mul]
  have hU : U₄.det=1 := by norm_num [U₄,Matrix.det_fin_two]
  have hL : L₄.det=1 := by norm_num [L₄,Matrix.det_fin_two]
  have hh := h 1 1 (near_one 2) Matrix.det_one (near_one 2) Matrix.det_one
  have hx := h U₄ 1 hu hU (near_one 2) Matrix.det_one
  have hy := h 1 L₄ (near_one 2) Matrix.det_one hl hL
  have hz := h U₄ L₄ hu hU hl hL
  norm_num [U₄,L₄,Matrix.det_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.one_apply] at hh hx hy hz
  have ht : A 0 1=0 := by
    apply mul_left_cancel₀ (show (8:ℤ_[2])≠0 by norm_num)
    linear_combination hh-hy
  have hf : A 0 0=0 := by
    apply mul_left_cancel₀ (show (64:ℤ_[2])≠0 by norm_num)
    linear_combination hx+hy-hz-hh
  exact ha (by rw [Matrix.det_fin_two,ht,hf,zero_mul,zero_mul,sub_zero])

private theorem escape_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ρ : G →* T} (hf : Full ρ) (hc : Continuous ρ)
    (A : T) (ha : A.det≠0) :
    ∃ u ∈ commutator G, ∃ v ∈ commutator G,
      (A * (ρ u)^2 * (ρ v)^2 - 1).det≠0 := by
  by_contra! h
  apply escape_line A ha
  intro X Y hx hd hy he
  obtain ⟨x,hx',rfl⟩ := hf X hx hd
  obtain ⟨y,hy',rfl⟩ := hf Y hy he
  have left (z) (hz : z ∈ commutator G) :
      (A * (ρ z)^2 * (ρ y)^2 - 1).det=0 := by
    have hk : IsClosed {g : G | (A * (ρ z)^2 * (ρ g)^2 - 1).det=0} :=
      isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const
    exact closure_minimal (fun g hg => h z hz g hg) hk hy'
  have hk : IsClosed {g : G | (A * (ρ g)^2 * (ρ y)^2 - 1).det=0} :=
    isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const
  exact closure_minimal (fun g hg => left g hg) hk hx'

variable {α β : ℚ} {U : Axes (Geom α β)} {χ : Quad ℚ}
  {Δ w t : ZI} {σ : GI} {S : Finset ℕ}

private theorem square_preserves (hw : w^2=Δ) (ht : t^4=2)
    {u : ReciprocalSums.Frobenius.base Δ} (hu : u ∈ commutator (ReciprocalSums.Frobenius.base Δ))
    (h : Signs Δ w t S σ) : Signs Δ w t S (σ*u.val^2) := by
  let L := ReciprocalSums.Frobenius.base Δ
  have h₀ : u.val ∈ ⁅L,L⁆ := project_comm (show L ≤ L from le_rfl) hu
  have hb := (⁅L,L⁆).pow_mem h₀ 2
  have hww : u.val^2 • w=w :=
    comm_fix_root (x:=w) (L:=L) (by rw [hw]) hb
  have ht' : u.val • (t^2)=t^2 :=
    comm_fix_root (x:=t^2) (L:=L) (by
      rw [← pow_mul,show (2:ℕ)*2=4 by decide,ht]
      exact fun a _ => i_nat a 2) h₀
  have hwt : u.val^2 • t=t := by
    rw [i_pow] at ht'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with h'|h' <;> simp [sq,mul_smul,h']
  refine ⟨(dyadicKernel _).mul_mem h.kernel (comm_le_kernel hb),
    by rw [mul_smul,hwt,h.tame],by rw [mul_smul,hww,h.ramified],?_⟩
  intro q hq x hx
  have hh : u.val^2 • x=x := comm_fix_root (x:=x) (L:=L)
    (by rw [hx];exact fun a _ => i_nat a q) hb
  rw [mul_smul,hh,h.flips q hq x hx]

theorem signs_moved (hf : Full (overCut U χ)) (hbase : ReciprocalSums.Frobenius.base Δ=cutGroup χ)
    (hw : w^2=Δ) (ht : t^4=2) (h : Signs Δ w t S σ) :
    ∃ τ : GI, Signs Δ w t S τ ∧ (action U τ-1).det≠0 := by
  have full : Full ((action U).comp (ReciprocalSums.Frobenius.base Δ).subtype) := by
    rw [hbase]
    exact hf
  have ha : (action U σ).det≠0 := by
    intro e
    have hh := congrArg Matrix.det (show action U σ * action U σ⁻¹ = 1 by
      rw [← map_mul,mul_inv_cancel,map_one])
    rw [Matrix.det_mul,e,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  obtain ⟨u,hu,v,hv,hd⟩ := escape_closed full
    ((action_continuous U).comp continuous_subtype_val) _ ha
  refine ⟨σ*u.val^2*v.val^2,square_preserves hw ht hv (square_preserves hw ht hu h),?_⟩
  rw [map_mul,map_mul,map_pow,map_pow]
  exact hd

end ReciprocalSums.CrossPrime.Triad
