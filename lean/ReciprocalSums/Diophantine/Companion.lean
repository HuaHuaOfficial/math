import ReciprocalSums.Isogenies.System
import ReciprocalSums.Diophantine.SiteFields
import ReciprocalSums.Diophantine.RestrictedReceiver
import ReciprocalSums.SelmerCompanions.JCompanion

/-! Sample-specific arithmetic over actual quadratic fields.
ReciprocalSums.SelmerCompanions.companion_trivial is for J(m,ℓ), not E(m) twisted by −ℓ.
The forward morphism transports exponent two, not triviality. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.Selmer
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
variable {m ε : ℚ} {K ℓ : ℕ} [hℓ : Fact ℓ.Prime] {χ : Quad ℚ}

theorem companion_exponent (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ)
    (hχ : Cuts (-(ℓ:ℚ)) χ) (x : (twistSystem m χ).Sel) : (2:ℕ) • x = 0 := by
  have hd : (ℓ:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  obtain ⟨hm,hl,-⟩ := s.gates
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(ι ℚ (ℓ:ℚ))) (show 0<2 by decide)
  let _ := ReciprocalSums.SelmerCompanions.companion_trivial s h
  apply transfer_two hm.ne' hl.ne hd hr hχ x
  apply (nonsplitIso m (ℓ:ℚ)).injective
  exact Subsingleton.elim _ _

theorem companion_tate (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ)
    (hχ : Cuts (-(ℓ:ℚ)) χ) : Subsingleton (Tate (twistSystem m χ).Sel) :=
  tate_zero_bounded (by decide : (2:ℕ) ≠ 0) (companion_exponent s h hχ)

theorem companion_character (ℓ : ℕ) [h : Fact ℓ.Prime] :
    ∃ χ : Quad ℚ, Cuts (-(ℓ:ℚ)) χ ∧ ∃ σ, χ σ ≠ 1 := by
  obtain ⟨χ,hχ⟩ := cuts_exists (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.out.ne_zero) :
    -(ℓ:ℚ) ≠ 0)
  refine ⟨χ,hχ,?_⟩
  by_contra! h'
  have hh : χ = 1 := by ext σ : 1;exact h' σ
  have hs := (hχ.eq_iff cuts_one).mp hh
  rw [div_one] at hs
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  have hp : (0:ℚ) < ℓ := by exact_mod_cast h.out.pos
  nlinarith [sq_nonneg r]

theorem companion_choice (s : Sample K ε m) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ψ : Quad ℚ),
      T < p ∧ p % 16 = 7 ∧ ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p ∧
      (∀ (q : ℕ) [Fact q.Prime], q ≤ T → IsSquare (-(p:ℚ_[q]))) ∧
      Cuts (-(p:ℚ)) ψ ∧ Module.finrank ℚ (cutField ψ) = 2 ∧
      Subsingleton (Tate (twistSystem m ψ).Sel) := by
  obtain ⟨p,hp,hT,hmod,hc,hl⟩ := ReciprocalSums.Arithmetic.Twisted.sample_companion s T
  obtain ⟨ψ,hψ,σ,hσ⟩ := companion_character p
  exact ⟨p,hp,ψ,hT,hmod,hc,hl,hψ,degree_two ψ hσ,companion_tate s hc hψ⟩

end ReciprocalSums.EllipticCurves.Center
