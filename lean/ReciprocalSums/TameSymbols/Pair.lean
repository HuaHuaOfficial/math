import ReciprocalSums.TameSymbols.Cup
import ReciprocalSums.TameSymbols.Lift
import ReciprocalSums.TameSymbols.Hilbert

/-!
# The tame pairings obstruct both orders of the cup product

The given place is lifted to an actual embedding of the fraction field
into ℚᵣ. The obstruction concerns continuous cochains on the full
absolute Galois group of the fraction field.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.HilbertSymbols

variable {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {r d n : ℕ} [hr : Fact r.Prime] {δ ω x : A}
    {K : Type} [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {χ ψ ξ : Quad K}

theorem place_pair (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (hd : d.Prime) (hm : d%4=3) (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) {f : A →+* ZMod r}
    (hx : Algebra.norm ℤ x=(r:ℤ)^n) (hns : ¬IsSquare (f (bar A x))) :
    ∃ φ : K →+* ℚ_[r],
      H (r:ℚ_[r]) (φ (algebraMap A K x))=1 ∧
      H (r:ℚ_[r]) (φ (algebraMap A K (bar A x)))=1 := by
  obtain ⟨g,hg,he⟩ := lift_order hd hm hδ hw (by omega : r≠d) f
  let u := (algebraMap ℤ_[r] ℚ_[r]).comp g
  have hu : Function.Injective u := (IsFractionRing.injective ℤ_[r] ℚ_[r]).comp hg
  let φ : K →+* ℚ_[r] := IsFractionRing.lift hu
  have hf (a : A) : φ (algebraMap A K a)=(g a:ℚ_[r]) := IsFractionRing.lift_algebraMap hu a
  refine ⟨φ,?_⟩
  rw [hf,hf]
  exact tame_pair hr8 hx hns he

theorem pair_obstruction
    (hd : d.Prime) (hm : d%4=3) (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) {f : A →+* ZMod r}
    (hx : Algebra.norm ℤ x=(r:ℤ)^n) (hns : ¬IsSquare (f (bar A x)))
    (hχ : Cuts (r:K) χ) (hψ : Cuts (algebraMap A K x) ψ)
    (hξ : Cuts (algebraMap A K (bar A x)) ξ) :
    (¬CupZero χ ψ ∧ ¬CupZero ψ χ) ∧ (¬CupZero χ ξ ∧ ¬CupZero ξ χ) := by
  obtain ⟨φ,h₁,h₂⟩ := place_pair K hd hm hδ hw hr8 hx hns
  rw [←map_natCast φ] at h₁ h₂
  exact ⟨⟨cup_obstruction hχ hψ φ h₁,cup_obstruction hψ hχ φ ((ReciprocalSums.HilbertSymbols.symm _ _).trans h₁)⟩,
    ⟨cup_obstruction hχ hξ φ h₂,cup_obstruction hξ hχ φ ((ReciprocalSums.HilbertSymbols.symm _ _).trans h₂)⟩⟩

end ReciprocalSums.TameSymbols
