import ReciprocalSums.Arithmetic.Shear
import ReciprocalSums.LinearGroups.Derived

/-! Non-solvability in every finite-index subgroup, on the actual
    geometric dyadic torsion of the selected Legendre curve. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Shear
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical
variable {K : ℕ} {m ε : ℚ}

def rho (m : ℚ) : Γ ℚ →* End (Geom m) where
  toFun σ := { toFun := act m σ, map_zero' := rfl, map_add' := act_add σ }
  map_one' := by
    apply AddMonoidHom.ext
    intro P
    exact act_one P
  map_mul' σ τ := by
    apply AddMonoidHom.ext
    intro P
    exact act_mul σ τ P

theorem sample_frame (h : Sample K ε m) : Frame (axis0 h) (axis1 h) := by
  have hm := h.gates.1.ne'
  have hl := h.gates.2.1.ne
  refine ⟨geometric_half hm hl,t0_double _ _,t1_double _ _,
    Affine.Point.some_ne_zero _,Affine.Point.some_ne_zero _,?_,?_⟩
  · simp [axis0,axis1,T₀,T₁]
  · intro x hx
    obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero hm) (emb_one hl) x hx
    rcases Int.units_eq_one_or u with rfl|rfl <;>
      rcases Int.units_eq_one_or v with rfl|rfl <;>
      simp [axis0,axis1,t01]

theorem sample_deep (h : Sample K ε m) (H : Subgroup (Γ ℚ)) [H.FiniteIndex]
    (n : ℕ) : ∃ z ∈ Subgroup.derivedSeries H n, ∀ b : ℕ, 0<b →
      ∃ (k : ℕ) (x : Geom m), (2^k:ℕ) • x=0 ∧ act m ((z : Γ ℚ)^b) x≠x := by
  obtain ⟨P,Q,σ,τ,hP,hQ,hσ,hσ',hτ,hτ'⟩ := sample_four h
  have f := sample_frame h
  have hfix : FixedTwo (rho m) := fun σ x hx =>
    geom_fixed_of_two h.gates.1.ne' h.gates.2.1.ne x hx σ
  have hg := first (g:=σ) f hfix hP hQ hσ hσ'
  have hh := first (g:=τ) f.swap hfix hQ hP hτ' hτ
  exact deep f hfix hg hh H n

end ReciprocalSums.Shear
