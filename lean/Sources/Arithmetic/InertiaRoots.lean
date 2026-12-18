import AstraInertiaFlip

/-! Prime-to-p square roots at odd p, including all roots of unity
    of two-power order. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction
open scoped Classical Pointwise Topology
variable {p b : ℕ} {g : GI} {x : ZI}

theorem atInertia_mul {f : GI} (Q : Ideal ZI)
    (hf : ∀ z, Ideal.Quotient.mk Q (f • z)=Ideal.Quotient.mk Q z)
    (hg : ∀ z, Ideal.Quotient.mk Q (g • z)=Ideal.Quotient.mk Q z) :
    ∀ z, Ideal.Quotient.mk Q ((f*g) • z)=Ideal.Quotient.mk Q z := by
  intro z
  rw [mul_smul,hf,hg]

theorem AtInertia.sq (hg : AtInertia p g) : AtInertia p (g^2) := by
  obtain ⟨Q,hQ,hc,he⟩ := hg
  rw [_root_.sq]
  exact ⟨Q,hQ,hc,atInertia_mul Q he he⟩

theorem AtInertia.root (hg : AtInertia p g) (hp : ¬p∣2)
    (hb : ¬p∣b) (hu : x∣(b:ZI)) (he : g • x^2=x^2) : g • x=x := by
  rw [i_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  obtain ⟨Q,hQ,hc,hg⟩ := hg
  have hz : (2 : ZI ⧸ Q) * Ideal.Quotient.mk Q x=0 := by
    have hh := hg x
    rw [h,map_neg] at hh
    rw [two_mul]
    exact (congrArg (fun t => t + Ideal.Quotient.mk Q x) hh.symm).trans (neg_add_cancel _)
  have h2 : (2 : ZI ⧸ Q)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp
  obtain ⟨v,hv⟩ := hu
  exfalso
  apply hb
  rw [← CharP.cast_eq_zero_iff (ZI ⧸ Q) p,←map_natCast (Ideal.Quotient.mk Q),hv,
    map_mul,(mul_eq_zero.mp hz).resolve_left h2,zero_mul]

theorem AtInertia.roots (hg : AtInertia p g) (hp : ¬p∣2)
    (hb : ¬p∣b) (n : ℕ) (hu : x^(2^n:ℕ)∣(b:ZI))
    (he : g • x^(2^n:ℕ)=x^(2^n:ℕ)) : g • x=x := by
  induction n generalizing x with
  | zero => simpa using he
  | succ n ih =>
    apply hg.root hp hb ((dvd_pow_self x (by positivity : 2^(n+1)≠0)).trans hu)
    rw [pow_succ',pow_mul] at hu he
    exact ih hu he

theorem AtInertia.cyclotomic (hg : AtInertia p g) (hp : ¬p∣2)
    (n : ℕ) (hx : x^(2^n:ℕ)=1) : g • x=x := by
  have h1 : ¬p∣1 := fun h => hp (h.trans (one_dvd _))
  apply hg.roots hp h1 n
  · rw [hx,Nat.cast_one]
  rw [hx,smul_one]

theorem AtInertia.rational (hg : AtInertia p g) (hp : ¬p∣2)
    (hb : ¬p∣b) (n : ℕ) (hx : x^(2^n:ℕ)=(b:ZI)) : g • x=x := by
  apply hg.roots hp hb n
  · rw [hx]
  rw [hx,i_nat]

end G5.AstraFrob
#print axioms G5.AstraFrob.AtInertia.roots

