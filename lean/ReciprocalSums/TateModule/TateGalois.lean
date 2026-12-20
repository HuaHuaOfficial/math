import ReciprocalSums.TateModule.TateAction
import ReciprocalSums.Arithmetic.TransferImage
import ReciprocalSums.SelmerCompanions.JTorsion
import ReciprocalSums.SelmerCompanions.JHalf

/-! The two-dimensional integral representation on the actual geometric
    J-torsion. Its kernel acts trivially at every finite level. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves WeierstrassCurve
open scoped Classical
variable {K : ℕ} {m ε : ℚ}

theorem J_frame (h : Sample K ε m) : Nonempty (Axes (ReciprocalSums.SelmerCompanions.Geom m (-1))) := by
  have hm := emb_zero h.gates.1.ne'
  have hl := emb_one h.gates.2.1.ne
  have hd : ι ℚ (-1)≠0 := by rw [map_neg,map_one];norm_num
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ m) (by decide : 0<2)
  apply axes_of_frame (p:=ReciprocalSums.SelmerCompanions.T₀ hm hl hd) (q:=ReciprocalSums.SelmerCompanions.T hm hl hd hr)
  refine ⟨ReciprocalSums.SelmerCompanions.geometric_half hm hl hd,ReciprocalSums.SelmerCompanions.double_T₀ hm hl hd,
    ReciprocalSums.SelmerCompanions.double_T hm hl hd hr,Affine.Point.some_ne_zero _,
    Affine.Point.some_ne_zero _,?_,?_⟩
  · intro he
    rw [ReciprocalSums.SelmerCompanions.T₀,ReciprocalSums.SelmerCompanions.T,Affine.Point.some.injEq] at he
    exact ReciprocalSums.SelmerCompanions.root_ne hd hl hr he.1.symm
  · intro P hP
    rw [ReciprocalSums.SelmerCompanions.add_T₀_T]
    exact ReciprocalSums.SelmerCompanions.two_cases hm hl hd hr P hP

def J_action (m : ℚ) : Γ ℚ →* ReciprocalSums.Shear.End (ReciprocalSums.SelmerCompanions.Geom m (-1)) where
  toFun := ReciprocalSums.Transfer.jAction m
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    exact ReciprocalSums.SelmerCompanions.act_one x
  map_mul' σ τ := by
    apply AddMonoidHom.ext
    intro x
    exact ReciprocalSums.SelmerCompanions.act_mul σ τ x

def J_axes (h : Sample K ε m) : Axes (ReciprocalSums.SelmerCompanions.Geom m (-1)) :=
  Classical.choice (J_frame h)

def J_matrix (h : Sample K ε m) : Γ ℚ →* Mat := matrix (J_axes h) (J_action m)

theorem J_detects (h : Sample K ε m) (σ : Γ ℚ) (he : J_matrix h σ=1)
    (n : ℕ) (x : ReciprocalSums.SelmerCompanions.Geom m (-1)) (hx : (2^n:ℕ) • x=0) :
    ReciprocalSums.SelmerCompanions.act m (-1) σ x=x :=
  matrix_detects (J_axes h) (J_action m) σ he n x hx

theorem J_matrix_deep (h : Sample K ε m) (H : Subgroup (Γ ℚ)) [H.FiniteIndex]
    (n : ℕ) : ∃ z ∈ Subgroup.derivedSeries H n, ∀ b : ℕ, 0<b →
      J_matrix h ((z : Γ ℚ)^b)≠1 := by
  obtain ⟨z,hz,ha⟩ := ReciprocalSums.Transfer.sample_J_deep h H n
  refine ⟨z,hz,?_⟩
  intro b hb he
  obtain ⟨k,x,hx,hm⟩ := ha b hb
  exact hm (J_detects h _ he k x hx)

end ReciprocalSums.TateModule
