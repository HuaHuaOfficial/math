import ReciprocalSums.SimultaneousPrimes.CrossRTrace
import ReciprocalSums.SimultaneousPrimes.CrossTally
import ReciprocalSums.PrimeSelection.CrossPCut
import ReciprocalSums.SimultaneousPrimes.CrossCompass

/-! Quadratic cut attached to a failure of the actual moving chart.
No normalized rational isomorphism and no conjectural parity are used. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.CrossX
open ReciprocalSums.EllipticCurves.Center Module
open ReciprocalSums.Selmer (Quad Γ Cuts DualTwo cuts_one)
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace Triad
structure CutData (α β : ℚ) (T ℓ : ℕ) (χ : Quad ℚ) : Prop where
  clean : CleanTwist T ℓ
  cuts : Cuts (-(ℓ:ℚ)) χ
  outside : ∃ τ, χ τ ≠ 1
  degree : finrank ℚ (cutField χ) = 2
  exponent : ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0
  empty : Subsingleton (Tate ((diagram α β).twist χ).Sel)
  low : BinaryCut ℚ_[2] (diagram α β) χ
  frame : RadicalFrame α β
  ordinary : ∀ P : Points α β, IsOfFinAddOrder P
  card : Nat.card (Sel α β) = 8
  failure : ∃ x y, EveryChart α β x y ∧ ¬ SplitChart α β x y
  binary : Nat.card (ReciprocalSums.EllipticCurves.byTwo (SelInf α β)).ker = 2

variable {α β x y : ℚ} {T ℓ : ℕ} {χ : Quad ℚ}

theorem cuts_negative [hℓ : Fact ℓ.Prime] (hχ : Cuts (-(ℓ:ℚ)) χ) :
    ∃ τ, χ τ ≠ 1 := by
  by_contra! h'
  have hh : χ = 1 := by ext σ : 1; exact h' σ
  have hs := (hχ.eq_iff cuts_one).mp hh
  rw [div_one] at hs
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  have hp : (0:ℚ) < ℓ := by exact_mod_cast hℓ.out.pos
  nlinarith [sq_nonneg r]

theorem cut_of_exponent [Fact ℓ.Prime] (hf : RadicalFrame α β)
    (h8 : Nat.card (Sel α β)=8) (hy : EveryChart α β x y) (hx : ¬ SplitChart α β x y)
    (hc : CleanTwist T ℓ) (hχ : Cuts (-(ℓ:ℚ)) χ)
    (ht : ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0) :
    CutData α β T ℓ χ := by
  have ha := (hf.pos.trans hf.lt).ne'
  have hb := hf.pos.ne'
  have hab := hf.lt.ne'
  obtain ⟨τ,hτ⟩ := cuts_negative hχ
  have hlow := paired_low (χ:=χ) (τ:=τ) ℚ_[2] ha hb hab h8 hy hx hτ ht
  exact ⟨hc,hχ,⟨τ,hτ⟩,degree_two χ hτ,ht,companion_vanish _ ht,
    hlow,hf,all_finite ha hb hab h8 hy hx,h8,⟨x,y,hy,hx⟩,exact_layer ha hb hab h8 hy hx⟩

theorem CutData.marks (hd : CutData α β T ℓ χ) {e : ℕ}
    {I : Type} (F : I → (diagram α β).hcycles χ) (he : ∀ i, (2:ℕ)^e • F i=0) :
    ∃ φ : I → Fin (2^e), ∀ i j, φ i=φ j →
      ∃ Q : Geom α β, (2:ℕ)^e • Q=0 ∧
        (diagram α β).hdiff χ Q=(8:ℕ) • ((F i).val-(F j).val) := by
  obtain ⟨x,y,hy,hx⟩ := hd.failure
  obtain ⟨τ,hτ⟩ := hd.outside
  exact class_marks (hd.frame.pos.trans hd.frame.lt).ne' hd.frame.pos.ne' hd.frame.lt.ne'
    hd.card hy hx hd.exponent hτ (hd.frame.cut_four χ) F he

end Triad

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem real_cut (hns : NonSplitB a b r s) {T ℓ : ℕ} [Fact ℓ.Prime] {χ : Quad ℚ}
    (hx : ¬ SplitChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s))
    (hc : CleanTwist T ℓ) (hχ : Cuts (-(ℓ:ℚ)) χ)
    (ht : ∀ z : ((Triad.diagram (alpha ((A:ℚ)/D) a b r s)
       (beta ((A:ℚ)/D) a b r s)).twist χ).Sel, (2:ℕ) • z=0) :
    Triad.CutData (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) T ℓ χ :=
  Triad.cut_of_exponent (d.radical_frame hp) (d.card_real hp hns) (d.cross_live hp hns)
    hx hc hχ ht

end MovingData
end ReciprocalSums.CrossPrime
