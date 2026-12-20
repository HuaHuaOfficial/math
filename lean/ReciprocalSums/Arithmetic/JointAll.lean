import ReciprocalSums.Arithmetic.JointChoice
import ReciprocalSums.Arithmetic.JointSigned

/-!
All old odd primes are covered, including those at which 2 is nonsquare.
The empty split family is allowed. A single d and a single pair (a,b)
work at every prime of the finite set.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Joint
open ReciprocalSums.Arithmetic.Twisted

variable {m ε : ℚ} {L : ℕ}

theorem sample_all (smp : ReciprocalSums.EllipticCurves.Sample L ε m) (T : ℕ) (S : Finset ℕ)
    (hp : ∀ q ∈ S, q.Prime) (ho : ∀ q ∈ S, Odd q) :
    ∃ (d : ℕ) (_ : Fact d.Prime), T < d ∧ d%16=7 ∧ Companion (1-m) m d ∧
      (∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ≤T → IsSquare (-(d:ℚ_[ℓ]))) ∧
      7<d ∧ (∀ q ∈ S, q < d ∧ q ∣ d+1) ∧
      ∃ a b : ℤ, a^2-2*b^2= -(d:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
        ∀ q ∈ S, ∀ t : ZMod q, t^2=2 →
          (a:ZMod q)+(b:ZMod q)*t ≠ 0 ∧
          (IsSquare ((a:ZMod q)+(b:ZMod q)*t) ↔ ¬ IsSquare (2+t)) := by
  let T' := T + S.sup id
  have hT : T ≤ T' := Nat.le_add_right _ _
  have hS (q : ℕ) (h : q∈S) : q ≤ T' :=
    (Finset.le_sup (f:=id) h).trans (Nat.le_add_left _ _)
  let f : ↥(splitSet S) → ℕ := Subtype.val
  have hinj : Function.Injective f := Subtype.val_injective
  have hfp (i : ↥(splitSet S)) : (f i).Prime := hp _ (split_mem.mp i.property).1
  have hf8 (i : ↥(splitSet S)) : f i%8=1 ∨ f i%8=7 := (split_mem.mp i.property).2
  obtain ⟨d,hd,hT',hd16,hcomp,hold,h7,hodd,_,a,b,ha,hb,ha4,hb4,hs⟩ :=
    sample_signed smp T' f hinj hfp hf8 (fun i => targetSign (f i))
      (fun i => targetSign_cases (f i))
  refine ⟨d,hd,hT.trans_lt hT',hd16,hcomp,fun ℓ _ hℓ => hold ℓ (hℓ.trans hT),
    h7,fun q hq => ⟨(hS q hq).trans_lt hT',hodd q (ho q hq) (hS q hq)⟩,
    a,b,ha,hb,ha4,hb4,?_⟩
  intro q hq t ht
  have : Fact q.Prime := ⟨hp q hq⟩
  have hq' : q ∈ splitSet S := split_mem.mpr ⟨hq,split_of_root (ho q hq) ht⟩
  obtain ⟨hn,he⟩ := hs ⟨q,hq'⟩ t ht
  exact ⟨hn,he.trans (targetSign_spec (ho q hq) ht)⟩

end ReciprocalSums.Joint
