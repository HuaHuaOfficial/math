import ReciprocalSums.Arithmetic.JointPrime
import ReciprocalSums.Arithmetic.JointReciprocity

/-!
All prescribed quadratic classes in the old prime fields are attained
by one normalized representative of -d and the same companion prime d.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Joint
open ReciprocalSums.Selmer ReciprocalSums.Arithmetic.Twisted ReciprocalSums.SqrtTwo

variable {I : Type} [Finite I] {m ε : ℚ} {L : ℕ}
  {q : I → ℕ} {c e χ : I → ℤ}

theorem joint_reciprocal (smp : ReciprocalSums.EllipticCurves.Sample L ε m) (T : ℕ)
    (hq : ∀ i, (q i).Prime) (hq8 : ∀ i, q i%8=1 ∨ q i%8=7)
    (hn : ∀ i, c i^2-2*e i^2=(q i:ℤ)) (hc : ∀ i, 0<c i) (he : ∀ i, 0<e i)
    (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    {σ : Γ ℚ} {r s w ζ z : Ω ℚ} {u : I → Ω ℚ}
    (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (hζ : IsPrimitiveRoot ζ (16*modulus m T q c e))
    (h₁ : σ r=r) (h₂ : σ s=s) (h₃ : σ w= -w) (h₄ : σ ζ=ζ^(8*modulus m T q c e-1))
    (hz : z^2=2) (hz' : σ z=z)
    (hu : ∀ i, (u i)^2=(c i:Ω ℚ)+(e i:Ω ℚ)*z)
    (hu' : ∀ i, σ (u i)=(χ i:Ω ℚ)*u i) :
    ∃ (d : ℕ) (_ : Fact d.Prime), T < d ∧ d%16=7 ∧ Companion (1-m) m d ∧
      (∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ≤T → IsSquare (-(d:ℚ_[ℓ]))) ∧
      7<d ∧ (∀ ℓ : ℕ, Odd ℓ → ℓ≤T → ℓ ∣ d+1) ∧
      (∀ i, q i < d ∧ q i ∣ d+1) ∧
      ∃ a b : ℤ, a^2-2*b^2= -(d:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
        ∀ i, ∀ t : ZMod (q i), t^2=2 →
          (a:ZMod (q i))+(b:ZMod (q i))*t ≠ 0 ∧
          (IsSquare ((a:ZMod (q i))+(b:ZMod (q i))*t) ↔ χ i=1) := by
  have ho (i : I) : Odd (q i) := Nat.odd_iff.mpr (by have := hq8 i; omega)
  obtain ⟨d,hd,hT,hd16,hsmp,hOld,h7,hodd,hvis,hroot,hsign⟩ :=
    joint_companion smp T ho (fun i => (hq i).pos) hn hχ
      hr hs hw hζ h₁ h₂ h₃ h₄ hz hz' hu hu'
  have hd8 : d%8=7 := by omega
  obtain ⟨a,b,ha,hb,ha4,hb4⟩ := negative_rep_eight hd.out hd8
  refine ⟨d,hd,hT,hd16,hsmp,hOld,h7,hodd,fun i => ⟨(hvis i).1,(hvis i).2.1⟩,
    a,b,ha,hb,ha4,hb4,?_⟩
  intro i
  have : Fact (q i).Prime := ⟨hq i⟩
  exact reciprocal_sign (hvis i).1 (hvis i).2.1 hd8 (hq8 i)
    ha hb ha4 hb4 (hn i) (hc i) (he i) hroot (fun t ht => (hsign i t ht).2)

end ReciprocalSums.Joint
