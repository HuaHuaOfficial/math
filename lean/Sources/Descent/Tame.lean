import ReceiverParameter

/-! All and only the odd primes of the given level. The first
orientation is determined by the genuine congruence on the CM pair. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open AstraSelmer AstraQuadraticOrder NumberField
variable {L : Type} [Field L] [NumberField L] {p N q : ℕ} [Fact p.Prime] [Fact q.Prime]

def tame (N : ℕ) := N.primeFactors.erase 2

theorem tame_odd {r : ℕ} (h : r ∈ tame N) : Odd r :=
  (Nat.mem_primeFactors.mp (Finset.mem_erase.mp h).2).1.odd_of_ne_two (Finset.mem_erase.mp h).1

namespace WithEis
variable (X : WithEis L p N q)

def Marked (b : ℕ → ℤ_[2]) : Prop := ∀ r ∈ tame N,
  ∃ (hd : r ∣ N) (P : Split (𝓞 L) r), P.l=(ZMod.castHom hd (ZMod r)).comp X.πN ∧
    Parameter X.S.e X.o (RingHom.ker P.l) (b r) ∧
    Parameter X.S.e X.o (RingHom.ker P.r) (-b r) ∧
    b r ≠ 0

theorem marked (hu : ∀ x : 𝓞 L, IsUnit x → x=1 ∨ x= -1) :
    ∃ b, X.Marked b := by
  have hl (r : ℕ) : ∃ t : ℤ_[2], r ∈ tame N →
      ∃ (hd : r ∣ N) (P : Split (𝓞 L) r), P.l=(ZMod.castHom hd (ZMod r)).comp X.πN ∧
        Parameter X.S.e X.o (RingHom.ker P.l) t ∧
        Parameter X.S.e X.o (RingHom.ker P.r) (-t) ∧ t ≠ 0 := by
    by_cases hr : r ∈ tame N
    · obtain ⟨h₂,hr₁⟩ := Finset.mem_erase.mp hr
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr₁
      letI : Fact r.Prime := ⟨hp⟩
      obtain ⟨P,hP⟩ := X.o.split_level X.πN X.root_zero hd
      obtain ⟨u,h₁,h₂',h₃⟩ := Parameter.pair P X.S.e X.o X.S.faithful hu X.odd h₂
      exact ⟨u,fun _ => ⟨hd,P,hP,h₁,h₂',h₃⟩⟩
    exact ⟨0,fun h => False.elim (hr h)⟩
  exact ⟨fun r => (hl r).choose,fun r => (hl r).choose_spec⟩

theorem determined {b c : ℕ → ℤ_[2]} (hb : X.Marked b) (hc : X.Marked c)
    (hu : ∀ x : 𝓞 L, IsUnit x → x=1 ∨ x= -1) (r : ℕ) (h : r ∈ tame N) :
    b r = c r := by
  obtain ⟨d,P,hP,hb',_⟩ := hb r h
  obtain ⟨d',Q,hQ,hc',_⟩ := hc r h
  rw [show P.l=Q.l from hP.trans hQ.symm] at hb'
  exact hb'.unique hc' hu

end WithEis
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.WithEis.marked
#print axioms DotsCurve.Center.Receiver.CM.WithEis.determined