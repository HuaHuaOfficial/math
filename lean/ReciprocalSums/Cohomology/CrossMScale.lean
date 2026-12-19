import ReciprocalSums.LevelStructures.CrossKTwist

/-! Rational square dilations commute on the entire geometric point group, not merely on the reduced coordinates. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι emb_zero sign sign_one)
open ReciprocalSums.EllipticCurves.Center
open scoped Classical
theorem rational_scale {α β r:ℚ} (hr:r≠0) :
    ∃ f:Geom α β →+ Geom (r^2*α) (r^2*β), Function.Injective f ∧
    ∀ (σ:Γ ℚ) P, f (G5.CTSk.act (stable α β) σ P)=
      G5.CTSk.act (stable (r^2*α) (r^2*β)) σ (f P) := by
  have h (x:ℚ) : ι ℚ (r^2*x)=(ι ℚ r)^2*ι ℚ x := by rw [map_mul,map_pow]
  refine ⟨reframe (emb_zero hr) (h α) (h β),
    (reframe_bijective (emb_zero hr) (h α) (h β)).injective,?_⟩
  intro σ P
  have hσ : σ (ι ℚ r)=sign (Ω ℚ) 1*ι ℚ r := by
    rw [sign_one,one_mul]
    exact σ.commutes r
  have hh:=conjugate_scale (emb_zero hr) (h α) (h β) σ 1 hσ P
  rw [System.twistOp,ite_eq_left rfl] at hh
  exact hh
end ReciprocalSums.CrossPrime.Triad
