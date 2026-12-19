import ReciprocalSums.ResidualRepresentations.Complex
import ReciprocalSums.ResidualRepresentations.Sample

/-!
# Vanishing of the eight-step transition on strict cohomology

Restriction just forgets the top coefficients, including those of the
chosen dyadic trivialization. This is the map induced on the quotient.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open scoped Classical
variable {K : Type} [Field K] {m D : K} {j n : ℕ} {P : Γ K → PS}
  {F : K →+* ℚ_[2]} {I : Set (Γ K)}

def trimCycles (h : j≤n) :
    cycles m D P I F n →+ cycles m D P I F j where
  toFun x := ⟨x.val,fun i hi => x.property.1 i (hi.trans h),
    fun τ hτ i hi => x.property.2.1 τ hτ i (hi.trans h),
    fun σ i hi => x.property.2.2 σ i (hi.trans h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def trim (h : j≤n) :
    StrictH1 m D P I F n →+ StrictH1 m D P I F j :=
  QuotientAddGroup.map _ _ (trimCycles h) (by
    intro x hx
    change ∀ σ, ∀ i ≤ n, x.val.1 σ i=boundary P x.val.2 σ i at hx
    exact fun σ i hi => hx σ i (hi.trans h))

theorem trim_trans {l : ℕ} (h : j≤n) (g : l≤j) (x : StrictH1 m D P I F n) :
    trim g (trim h x)=trim (g.trans h) x :=
  QuotientAddGroup.induction_on x (fun _ => rfl)

variable {L : IntermediateField ℚ AA} {u : ℚ} {r : ℕ}
  {ρ : Γ L →* L.fixingSubgroup} {S : Finset ℕ} {ξ : Γ L →* Digit n}

theorem Detects.zero (h : Detects u ρ r S ξ) {E : L} (hE : E≠0)
    (w : L →+* ℚ_[2]) (hj : j+8<2^n) :
    trim (m:=(u:L)) (D:=E) (P:=series ξ) (I:=outside ρ r S) (F:=w)
      (show j≤j+8 by omega) = 0 := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro y
  change QuotientAddGroup.mk (trimCycles (show j≤j+8 by omega) y) = (0 :
    StrictH1 (u:L) E (series ξ) (outside ρ r S) w j)
  rw [QuotientAddGroup.eq_zero_iff]
  exact h E hE w j hj y.val.1 y.val.2 y.property.1
    (fun τ hτ i hi => y.property.2.1 τ hτ i (by omega))
    (fun σ i hi => y.property.2.2 σ i (by omega))

end ReciprocalSums.ResidualRepresentations
