import ReciprocalSums.QuadraticTwists.Branches
import ReciprocalSums.QuadraticTwists.Adjust
import ReciprocalSums.Arithmetic.FiniteD

/-!
# Eliminating the quartic branch at the companion prime

The adjusted multiplier is locally in the untwisted D image at all
finite places. Its sign follows from the Hilbert product formula paired
with a negative B class. Only the two scalar representatives then remain.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Frobenius
variable {K ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ε m w t d u v : ℚ}

theorem scalar_class (hm : m≠0) (hd : d≠0)
    (h : IsSquare (w/d) ∨ IsSquare (w/d/m)) :
    Scaled (1-m) d 0 w 0 := by
  rcases h with h|h
  · obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
    rw [div_eq_iff hd] at hz
    exact ⟨z,0,by rw [hz];unfold sqU;ring,by simp [sqV]⟩
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  rw [div_eq_iff hm,div_eq_iff hd] at hz
  exact ⟨-z,z,by rw [hz];unfold sqU;ring,by unfold sqV;ring⟩

theorem class_at_new (hm : m≠0) (hs : IsSquare (m:ℚ_[ℓ]))
    (hc : t=w ∨ t=w/(-(ℓ:ℚ))) (h : IsSquare t ∨ IsSquare (t/m)) :
    IsSquare (w:ℚ_[ℓ]) ∨ IsSquare ((w:ℚ_[ℓ])/(-ℓ)) := by
  have ht : IsSquare (t:ℚ_[ℓ]) := by
    rcases h with h|h
    · exact ReciprocalSums.Diophantine.Parity.Sq.of_rat _ h
    have he : IsSquare ((t/m:ℚ):ℚ_[ℓ]) := ReciprocalSums.Diophantine.Parity.Sq.of_rat _ h
    rw [Rat.cast_div] at he
    simpa only [div_mul_cancel₀ _ (show (m:ℚ_[ℓ])≠0 from Rat.cast_ne_zero.mpr hm)] using he.mul hs
  rcases hc with rfl|rfl
  · exact Or.inl ht
  exact Or.inr (by simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_natCast] using ht)

theorem descent_nonzero (s : ReciprocalSums.EllipticCurves.Sample K ε m) (h : Companion (1-m) m ℓ)
    (hu : u≠0) (hv : v≠0) (hn : quadNorm (1-m) u v≠0)
    (g : Everywhere (1-m) m ℓ u v) :
    Scaled (1-m) 1 0 u v ∨ Scaled (1-m) (-(ℓ:ℚ)) 0 u v := by
  obtain ⟨hm,hl,-⟩ := s.gates
  obtain ⟨w,hw,hs⟩ := sample_branches s h hu hv hn g
  obtain ⟨t,ht,hc,he⟩ := adjust_exists ℓ hw
  have hq := finite_D_square s ht (adjusted_D hl h hw ht hc he hs g)
  rcases hs with hs|hs
  · rcases hc with rfl|rfl
    · left
      exact scaled_trans (scalar_class hm.ne' one_ne_zero (by simpa using hq)) hs
    right
    exact scaled_trans (scalar_class hm.ne'
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) hq) hs
  obtain ⟨ho,ha,hb,hc₁,hc₂,hc₃,-⟩ := h
  have ht' := class_at_new hm.ne' hc₁ hc hq
  have hcast (a : ℚ) : Rat.castHom ℚ_[ℓ] a=(a:ℚ_[ℓ]) := rfl
  have hs' : Scaled ((1-m:ℚ):ℚ_[ℓ]) 0 (2*w) u v := by
    simpa only [hcast,Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat] using scaled_map (Rat.castHom ℚ_[ℓ]) hs
  exact (multiplier_exclude ho ha hb (by push_cast;ring) hc₁ hc₂ hc₃
    (Rat.cast_ne_zero.mpr hw) ht' (scale_local hs' (g.2 ℓ))).elim

end ReciprocalSums.Arithmetic.Twisted
