import ReciprocalSums.ResidualRepresentations.Lower

/-!
# Precision loss on the residual extension

One application of scalar control handles the quotient. Its precision
is sufficient for a second application on the invariant line. The
result identifies the very same boundary as the prescribed local one.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.TameSymbols PowerSeries ReciprocalSums.EllipticCurves.Tower
open scoped Classical

variable {K : Type} [Field K] {j : ℕ} {P a b : Γ K → PS} {e : Γ K → ZMod 2}
    {F : K →+* ℚ_[2]} {I : Set (Γ K)}

def Strict (P : Γ K → PS) (F : K →+* ℚ_[2]) (I : Set (Γ K)) (k : ℕ) : Prop :=
  ∀ (c : Γ K → PS) (v : PS), CocTo (k+4) P c →
    (∀ τ ∈ I, ∀ i ≤ k+3, coeff i (c τ)=0) →
    (∀ σ, ∀ i ≤ k+1, coeff i (c (resGal F σ))=coeff i ((P (resGal F σ)-1)*v)) →
    ∀ σ, ∀ i ≤ k, coeff i (c σ)=coeff i ((P σ-1)*v)

theorem two_lines (hp : ActTo (j+4) P) (he : CharOn ⊤ e)
    (hi : ∀ τ ∈ I, e τ=0) (hs : Strict P F I j) (hs' : Strict P F I (j+4))
    (ha : Upper (j+4) P e a b) (hb : CocTo (j+8) P b)
    (hu : ∀ τ ∈ I, ∀ i ≤ j+7, coeff i (a τ)=0 ∧ coeff i (b τ)=0)
    (v w : PS)
    (hl : ∀ σ, ∀ i ≤ j+5, let τ := resGal F σ
      coeff i (a τ)=coeff i (P τ*(v+C (e τ)*w)-v) ∧
      coeff i (b τ)=coeff i ((P τ-1)*w)) :
    ∀ τ, ∀ i ≤ j, coeff i (a τ)=coeff i (P τ*(v+C (e τ)*w)-v) ∧
      coeff i (b τ)=coeff i ((P τ-1)*w) := by
  have hv := hs' b w hb (fun τ ht i h => (hu τ ht i h).2)
    (fun σ i h => (hl σ i h).2)
  have hc := lower_action hp he ha hv
  have hi' (τ : Γ K) (ht : τ∈I) (i : ℕ) (h : i≤j+3) :
      coeff i (correction P e a w τ)=0 := by
    rw [correction,hi τ ht,map_zero,zero_mul,mul_zero,sub_zero]
    exact (hu τ ht i (by omega)).1
  have hx := hs _ v hc hi' (fun σ i h =>
    (corrected_iff _ _ _ _ _).mpr (hl σ i (by omega)).1)
  exact fun τ i h => ⟨(corrected_iff _ _ _ _ _).mp (hx τ i h),hv τ i (by omega)⟩

end ReciprocalSums.ResidualRepresentations
