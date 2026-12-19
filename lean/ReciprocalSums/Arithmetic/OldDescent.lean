import ReciprocalSums.QuadraticTwists.Finish

/-!
# Positive classes on the original nonsplit curve

For a positive norm the B image has only the possibilities 1 and l.
The multiplier then has class 1 or m, so is a square in the quadratic
algebra. The surviving representatives 1 and 2t come from torsion.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Diophantine.Cover ReciprocalSums.Frobenius
variable {K : ℕ} {ε m u v w : ℚ}

def OriginalEvery (m u v : ℚ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Local ((1-m:ℚ):ℚ_[p]) m (-1) u v

theorem old_multiplier (s : ReciprocalSums.EllipticCurves.Sample K ε m) (hw : w≠0)
    (hs : Scaled (1-m) w 0 u v ∨ Scaled (1-m) 0 (2*w) u v)
    (g : OriginalEvery m u v) : IsSquare w ∨ IsSquare (w/m) := by
  apply finite_D_square s hw
  intro p hp
  have hcast (a : ℚ) : Rat.castHom ℚ_[p] a=(a:ℚ_[p]) := rfl
  apply D_at_old (Rat.cast_ne_zero.mpr (sub_pos.mpr s.gates.2.1).ne') (by push_cast;ring)
    (neg_ne_zero.mpr one_ne_zero) (Rat.cast_ne_zero.mpr hw) (by rw [neg_neg];exact IsSquare.one)
    _ (g p)
  rcases hs with hs|hs
  · left
    simpa only [hcast,Rat.cast_zero] using scaled_map (Rat.castHom ℚ_[p]) hs
  right
  simpa only [hcast,Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat] using
    scaled_map (Rat.castHom ℚ_[p]) hs

theorem old_positive (s : ReciprocalSums.EllipticCurves.Sample K ε m)
    (hn : 0 < quadNorm (1-m) u v) (g : OriginalEvery m u v) :
    Scaled (1-m) 1 0 u v ∨ Scaled (1-m) 0 2 u v := by
  obtain ⟨hm,hl,-⟩ := s.gates
  have hb : AllB m (quadNorm (1-m) u v) := by
    refine ⟨Or.inl (Real.isSquare_iff.mpr (by exact_mod_cast hn.le)),?_⟩
    intro p hp
    rw [cast_norm]
    exact old_B (by push_cast;ring) (by exact_mod_cast hn.ne') (g p)
  rcases B_positive s hn hb with h|h
  · obtain ⟨w,hw,hs⟩ := scalar_of_norm hn.ne' h
    have hc := old_multiplier s hw (Or.inl hs) g
    left
    exact scaled_trans (scalar_class hm.ne' one_ne_zero (by simpa using hc)) hs
  obtain ⟨w,hw,hs⟩ := scalar_of_norm_lambda (sub_pos.mpr hl).ne' hn.ne' h
  have hc := old_multiplier s hw (Or.inr hs) g
  have hw' : Scaled (1-m) 1 0 w 0 := scalar_class hm.ne' one_ne_zero (by simpa using hc)
  obtain ⟨a,c,h₁,h₂⟩ := hw'
  unfold sqU at h₁
  unfold sqV at h₂
  right
  apply scaled_trans _ hs
  refine ⟨a,c,?_,?_⟩
  · unfold sqU
    linear_combination -2*(1-m)*h₂
  unfold sqV
  linear_combination 2*h₁+4*h₂

end ReciprocalSums.Arithmetic.Twisted
