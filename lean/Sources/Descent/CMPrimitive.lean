import ReceiverCMEulerNonzero

/-! Primitive finite CM identity for every level, using actual ideal
translations on the marked pair, with compatible labels in all layers.
The Galois reciprocity, elliptic logarithm and integral measure
comparison are separate assertions, not fields of this construction. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic NumberField
namespace Tate
variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable {n p N q : ℕ} {K : Type*} [Field K] [CharZero K]
variable {f : Form p N} {o : Oriented A f} {e : A →+* ℤ_[2]}
variable (D : Fibre e o n) (π : A →+* ZMod N) (B : Reps A N q)
variable (θ : AddChar (ZMod (2^n)) K) (ψ : AddChar (R n) K)
variable [Fintype (ClassGroup A)] (a : ClassGroup A → ℤ_[2])

def primitiveSum (σ : ℕ → Disk A n ≃ Disk A n) (u v : ℕ → K)
    (G : PairClass → K) (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K) : K :=
  orbital θ ψ a (sieve σ u v (raised D π B G L) (tame N).toList)

theorem m2 (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive)
    {b : ℕ → ℤ_[2]} {σ : ℕ → Disk A n ≃ Disk A n}
    (hσ : ∀ r ∈ tame N, ∀ d, coord a (σ r d) = coord a d + red n (b r))
    (u v : ℕ → K) (G : PairClass → K)
    (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K) :
    kernel θ ψ 1 * primitiveSum D π B θ ψ a σ u v G L =
      trSum θ a (G ∘ D.genuine π B) * Eulers θ N b u v := by
  rw [primitiveSum,global_fourier θ ψ a hn ht hz,all_steps θ a _ u v _
    (b:=b) (fun r hr => hσ r (Finset.mem_toList.mp hr)),
    Finset.prod_map_toList,lower_terms D π B θ a hn ht,Eulers,mul_comm]

theorem eis_iff {b c : ℕ → ℤ_[2]} {σ : ℕ → Disk A n ≃ Disk A n}
    (hc : ∀ r ∈ tame N, c r = b r ∨ c r = -b r)
    (hb : ∀ r ∈ tame N, b r ≠ 0) (hn : threshold N b < n)
    (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive)
    (hσ : ∀ r ∈ tame N, ∀ d, coord a (σ r d) = coord a d + red n (c r))
    (G : PairClass → K) (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K) :
    primitiveSum D π B θ ψ a σ (eisA K) (eisB K) G L = 0 ↔
      trSum θ a (G ∘ D.genuine π B) = 0 := by
  have hn' := lt_of_le_of_lt (Nat.zero_le _) hn
  have he := m2 D π B θ ψ a hn' ht hz hσ (eisA K) (eisB K) G L
  rw [← mul_eq_zero_iff_left (gauss_ne θ ψ hn' ht hz),he,
    mul_eq_zero_iff_right (eulers_ne θ hc hb hn ht)]

end Tate

namespace WithEis
open Tate
variable {p N q n : ℕ} {L : Type} [Field L] [NumberField L]
variable [Fact p.Prime] [Fact q.Prime] (X : WithEis L p N q)

def Shifts (a : ClassGroup (𝓞 L) → ℤ_[2]) (b : ℕ → ℤ_[2])
    (D : Fibre X.S.e X.o n) (σ τ : ℕ → Disk (𝓞 L) n ≃ Disk (𝓞 L) n) : Prop :=
  ∀ r ∈ tame N, ∃ (h : r ∣ N) (P : Split (𝓞 L) r),
    P.l=(ZMod.castHom h (ZMod r)).comp X.πN ∧
    D.Translates X.πN X.R (RingHom.ker P.l) (b r) (σ r) ∧
    D.Translates X.πN X.R (RingHom.ker P.r) (-b r) (τ r) ∧
    (∀ d, coord a (σ r d) = coord a d + red n (b r)) ∧
    (∀ d, coord a (τ r d) = coord a d + red n (-b r))

theorem shifts {b : ℕ → ℤ_[2]} (hb : X.Marked b)
    (hu : ∀ x : 𝓞 L, IsUnit x → x=1 ∨ x= -1) :
    ∃ a, Labels (e:=X.S.e) (o:=X.o) X.R a ∧
      ∀ n, ∃ D : Fibre X.S.e X.o n, ∃ σ τ, X.Shifts a b D σ τ := by
  obtain ⟨a,ha⟩ := labels (e:=X.S.e) (o:=X.o) X.R X.even X.odd
  refine ⟨a,ha,?_⟩
  intro n
  obtain ⟨D,_,_,_,_,_,hd⟩ := X.layer hb hu n
  choose h P hp hg ht using hd
  choose! σ hσ using hg
  choose! τ hτ using ht
  refine ⟨D,σ,τ,?_⟩
  intro r hr
  exact ⟨h r hr,P r hr,hp r hr,hσ r hr,hτ r hr,
    translated D X.πN X.R ha X.even hu (hσ r hr),
    translated D X.πN X.R ha X.even hu (hτ r hr)⟩

end WithEis
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Tate.m2
#print axioms DotsCurve.Center.Receiver.CM.Tate.eis_iff
#print axioms DotsCurve.Center.Receiver.CM.WithEis.shifts