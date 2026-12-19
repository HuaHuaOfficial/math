import ReciprocalSums.QuadraticTwists.Scalar
import ReciprocalSums.QuadraticTwists.Projection
import ReciprocalSums.QuadraticTwists.Small

/-!
# Two explicit possibilities for a locally soluble quadratic-algebra class
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted

theorem sample_branches {K ℓ : ℕ} [Fact ℓ.Prime] {ε m u v : ℚ}
    (s : ReciprocalSums.EllipticCurves.Sample K ε m) (h : Companion (1-m) m ℓ)
    (hu : u≠0) (hv : v≠0) (hn : quadNorm (1-m) u v≠0)
    (g : Everywhere (1-m) m ℓ u v) :
    ∃ w : ℚ, w≠0 ∧
      (Scaled (1-m) w 0 u v ∨ Scaled (1-m) 0 (2*w) u v) := by
  obtain ⟨hm,hl,-⟩ := s.gates
  have hp := real_positive hm (sub_add_cancel 1 m) hn g
  rcases B_positive s hp (project_norm hm hl h hu hv hn g) with h|h
  · obtain ⟨w,hw,hs⟩ := scalar_of_norm hn h
    exact ⟨w,hw,Or.inl hs⟩
  obtain ⟨w,hw,hs⟩ := scalar_of_norm_lambda (sub_pos.mpr hl).ne' hn h
  exact ⟨w,hw,Or.inr hs⟩

end ReciprocalSums.Arithmetic.Twisted
