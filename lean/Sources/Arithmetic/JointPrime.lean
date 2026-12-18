import AstraJointField
import AstraJointResidue
import AstraCompanionPrime

/-!
One prime supplies all the old local conditions of the companion twist
and every new signed test. The input action is required at a single
explicit modulus. Involution congruence is invoked exactly once.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint
open AstraSelmer AstraTwisted NumberField G5.AstraFrob

variable {I : Type} [Finite I] {m ε : ℚ} {L : ℕ}
  {q : I → ℕ} {c e χ : I → ℤ}

def cutoff (m : ℚ) (T : ℕ) (q : I → ℕ) (c e : I → ℤ) : ℕ := by
  let _ := Fintype.ofFinite I
  exact T + bound m + 8 + Finset.univ.sup (fun i => q i + (c i).natAbs + (e i).natAbs)

def modulus (m : ℚ) (T : ℕ) (q : I → ℕ) (c e : I → ℤ) : ℕ :=
  oddModulus (cutoff m T q c e)

theorem modulus_pos (m : ℚ) (T : ℕ) (q : I → ℕ) (c e : I → ℤ) :
    0 < modulus m T q c e := by
  unfold modulus
  have := Nat.odd_iff.mp (odd_modulus (cutoff m T q c e))
  omega

theorem cutoff_ge (m : ℚ) (T : ℕ) (q : I → ℕ) (c e : I → ℤ) :
    T + bound m + 8 ≤ cutoff m T q c e ∧
    ∀ i, q i + (c i).natAbs + (e i).natAbs ≤ cutoff m T q c e := by
  let _ := Fintype.ofFinite I
  unfold cutoff
  refine ⟨Nat.le_add_right _ _, fun i => ?_⟩
  exact (Finset.le_sup (f:=fun i => q i + (c i).natAbs + (e i).natAbs)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

theorem joint_companion (smp : DotsCurve.Sample L ε m) (T : ℕ)
    (ho : ∀ i, Odd (q i)) (hpos : ∀ i, 0<q i)
    (hn : ∀ i, c i^2-2*e i^2=(q i:ℤ)) (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    {σ : Γ ℚ} {r s w ζ z : Ω ℚ} {u : I → Ω ℚ}
    (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (hζ : IsPrimitiveRoot ζ (16*modulus m T q c e))
    (h₁ : σ r=r) (h₂ : σ s=s) (h₃ : σ w= -w) (h₄ : σ ζ=ζ^(8*modulus m T q c e-1))
    (hz : z^2=2) (hz' : σ z=z)
    (hu : ∀ i, (u i)^2=(c i:Ω ℚ)+(e i:Ω ℚ)*z)
    (hu' : ∀ i, σ (u i)=(χ i:Ω ℚ)*u i) :
    ∃ (p : ℕ) (_ : Fact p.Prime), T < p ∧ p%16=7 ∧ Companion (1-m) m p ∧
      (∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ≤T → IsSquare (-(p:ℚ_[ℓ]))) ∧
      7<p ∧ (∀ ℓ : ℕ, Odd ℓ → ℓ≤T → ℓ ∣ p+1) ∧
      (∀ i, q i < p ∧ q i ∣ p+1 ∧ (c i).natAbs < p ∧ (e i).natAbs < p) ∧
      (∃ t : ZMod p, t^2=2) ∧ ∀ i, ∀ t : ZMod p, t^2=2 →
        (c i:ZMod p)+(e i:ZMod p)*t ≠ 0 ∧
        (IsSquare ((c i:ZMod p)+(e i:ZMod p)*t) ↔ χ i=1) := by
  let B := cutoff m T q c e
  let M := modulus m T q c e
  have hM : Odd M := odd_modulus B
  have hM' : 0<M := modulus_pos m T q c e
  obtain ⟨K,F,N,δ,R,S,W,Z,A,U,hδ,hne,hR,hS,hW,hZ,dR,dS,dW,dZ,hA,dA,hU,dU⟩ :=
    joint_field smp hM' hχ hr hs hw hζ h₁ h₂ h₃ h₄ hz hz' hu hu'
  obtain ⟨p,hp,hL,k,Fk,hC,ρ,hf⟩ := involution_congruence δ hδ hne (16*M+B)
  have fp : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm,hl,-⟩ := smp.gates
  have hB : T + bound m + 8 ≤ B := (cutoff_ge m T q c e).1
  have hq (i : I) : q i + (c i).natAbs + (e i).natAbs ≤ B :=
    (cutoff_ge m T q c e).2 i
  have hp' : bound m < p := by omega
  have h₂p : 2 < p := by omega
  have hd : m.den < p := by unfold bound at hp';omega
  obtain ⟨hc,hM₀⟩ := integral_cyclo_congruence hM (by omega : 16*M<p) hZ dZ hf
  obtain ⟨hv,hy⟩ := units_above hm hl hp'
  obtain ⟨ha,hb,ht⟩ := frobenius_local h₂p hv hy hd hR hS hW dR dS dW hf
  have hlt (i : I) : q i < p := by have := hq i; omega
  have hdv (i : I) : q i ∣ p+1 :=
    (dvd_modulus (ho i) (show q i ≤ B by have := hq i; omega)).trans hM₀
  refine ⟨p,fp,by omega,hc,⟨h₂p.ne',hv,hy,ha,hb,ht,?_⟩,
    fun ℓ _ hℓ => old_splitting hc hM₀ (show ℓ≤B by omega),by omega,
    fun ℓ hℓ hT => (dvd_modulus hℓ (show ℓ≤B by omega)).trans hM₀,?_,
    joint_residue hc ho hpos hlt hdv hn hχ hA dA hU dU hf⟩
  · intro ℓ hℓ _
    by_cases he : ℓ≤B
    · exact Or.inl (old_splitting hc hM₀ he)
    exact Or.inr ⟨by omega,units_above hm hl (by omega)⟩
  intro i
  have := hq i
  exact ⟨hlt i,hdv i,by omega,by omega⟩

end G5.AstraJoint
#check G5.AstraJoint.joint_companion
#print axioms G5.AstraJoint.modulus_pos
#print axioms G5.AstraJoint.cutoff_ge
#print axioms G5.AstraJoint.joint_companion
