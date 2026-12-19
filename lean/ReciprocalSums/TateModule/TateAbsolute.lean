import ReciprocalSums.TateModule.TateLine
import ReciprocalSums.TateModule.TateGalois

/-! No CM assertion or open-image theorem is used. All restrictions
    come from the actual dyadic representation of the selected J. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer
variable {m ε : ℚ} {K : ℕ}
  (h : Sample K ε m) (H : Subgroup (Γ ℚ))
  (k : Type*) [Field k] [Algebra ℚ_[2] k]

def embed : ℤ_[2] →+* k := (algebraMap ℚ_[2] k).comp (algebraMap ℤ_[2] ℚ_[2])

theorem embed_injective : Function.Injective (embed k) :=
  (algebraMap ℚ_[2] k).injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])

def J_rep : H →* Two k :=
  ((embed k).mapMatrix).toMonoidHom.comp ((J_matrix h).comp H.subtype)

theorem J_rep_ne_one {g : H} (he : J_matrix h g.val≠1) : J_rep h H k g≠1 := by
  intro e
  apply he
  apply Matrix.map_injective (embed_injective k)
  change (embed k).mapMatrix (J_matrix h g.val)=(embed k).mapMatrix (1 : Mat)
  rw [map_one]
  exact e

variable [H.FiniteIndex]

theorem rep_deep (n : ℕ) : ∃ g ∈ Subgroup.derivedSeries H n, J_rep h H k g≠1 := by
  obtain ⟨g,hg,he⟩ := J_matrix_deep h H n
  exact ⟨g,hg,J_rep_ne_one h H k (by simpa using he 1 (by decide))⟩

theorem absolute_irreducible (n : ℕ) (S : Submodule k (Fin 2 → k))
    (hs : ∀ g ∈ Subgroup.derivedSeries H n, ∀ x ∈ S, J_rep h H k g *ᵥ x ∈ S) :
    S=⊥ ∨ S=⊤ :=
  no_subspace (J_rep h H k) _ (rep_deep h H k (n+1+1)) S hs

theorem change_trace [CharZero k] (n : ℕ) (C : Two k) :
    ∃ g ∈ Subgroup.derivedSeries H (n+1), (J_rep h H k g).det=1 ∧
      (C * J_rep h H k g).trace≠2 := by
  exact varies (J_rep h H k) (rep_deep h H k) n C

end ReciprocalSums.TateModule
