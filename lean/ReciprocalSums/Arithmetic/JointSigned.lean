import ReciprocalSums.Arithmetic.JointReciprocal
import ReciprocalSums.Sieve.RootJointFamily

/-! A single companion prime with arbitrary independent prescribed signs.
The norm representatives and the action used for Frobenius are constructed. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Joint
open ReciprocalSums.Arithmetic.Twisted ReciprocalSums.SqrtTwo

variable {m ε : ℚ} {L : ℕ}

theorem sample_signed {I : Type} [Finite I] (smp : ReciprocalSums.EllipticCurves.Sample L ε m) (T : ℕ)
    (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (hq8 : ∀ i, q i%8=1 ∨ q i%8=7)
    (χ : I → ℤ) (hχ : ∀ i, χ i=1 ∨ χ i= -1) :
    ∃ (d : ℕ) (_ : Fact d.Prime), T < d ∧ d%16=7 ∧ Companion (1-m) m d ∧
      (∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ≤T → IsSquare (-(d:ℚ_[ℓ]))) ∧
      7<d ∧ (∀ ℓ : ℕ, Odd ℓ → ℓ≤T → ℓ ∣ d+1) ∧
      (∀ i, q i < d ∧ q i ∣ d+1) ∧
      ∃ a b : ℤ, a^2-2*b^2= -(d:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
        ∀ i, ∀ t : ZMod (q i), t^2=2 →
          (a:ZMod (q i))+(b:ZMod (q i))*t ≠ 0 ∧
          (IsSquare ((a:ZMod (q i))+(b:ZMod (q i))*t) ↔ χ i=1) := by
  have ho (i : I) : Odd (q i) := Nat.odd_iff.mpr (by have := hq8 i; omega)
  choose c e hce using (fun i : I => positive_rep (hq i) (hq8 i))
  have hn (i : I) := (hce i).1
  obtain ⟨σ,r,s,w,ζ,z,u,hr,hs,hw,hζ,h₁,h₂,h₃,h₄,hz,hz',hu,hu'⟩ :=
    G5.RootJoint.sample_joint smp (modulus_pos m T q c e) q hinj hq ho c e χ hn hχ
  exact joint_reciprocal smp T hq hq8 hn (fun i => (hce i).2.1) (fun i => (hce i).2.2)
    hχ hr hs hw hζ h₁ h₂ h₃ h₄ hz hz' hu hu'

end ReciprocalSums.Joint
