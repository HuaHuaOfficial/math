import ReciprocalSums.Quantitative.FivePrimes
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Associated

/-! # Independent local cosets for quantitative prime values

Each rational prime gets an arbitrary positive precision and two natural
representatives. A congruence coset has representatives of this form even
when defined by p-adic centres. The conclusion counts pairs satisfying
*all* the original congruences at once.
-/
open ReciprocalSums.CrossPrime
namespace ReciprocalSums.Quantitative
set_option autoImplicit false
variable {k : ℕ}

structure Cosets (k : ℕ) where
  forms : Forms k
  u₀ : ℚ
  u₁ : ℚ
  v₀ : ℚ
  v₁ : ℚ
  S : Finset ℕ
  primes : ∀ p ∈ S, Nat.Prime p
  depth : ℕ → ℕ
  rx : ℕ → ℕ
  ry : ℕ → ℕ
  powers : ℕ → Slot k → ℕ

namespace Cosets
variable (C : Cosets k)

def m (p : ℕ) := p ^ (C.depth p + 1)

def Stays (p : ℕ) (x y : ℤ) : Prop :=
  x ≡ C.rx p [ZMOD C.m p] ∧ y ≡ C.ry p [ZMOD C.m p]

theorem mpos (p : ℕ) (hp : p ∈ C.S) : 0 < C.m p :=
  pow_pos (C.primes p hp).pos _

def combine (r : ℕ → ℕ) : { x // ∀ p ∈ C.S, x ≡ r p [MOD C.m p] } :=
  Nat.chineseRemainderOfFinset r C.m C.S (fun p hp => (C.mpos p hp).ne') (by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (C.primes p hp) (C.primes q hq)).mpr hne).pow _ _)

def frame : Frame k :=
  ⟨C.forms, C.u₀, C.u₁, C.v₀, C.v₁, ∏ p ∈ C.S, C.m p,
    (C.combine C.rx).val, (C.combine C.ry).val, C.S, C.powers⟩

theorem positive : 0 < C.frame.modulus :=
  Finset.prod_pos C.mpos

theorem support (p : ℕ) : p ∈ C.frame.S ↔ p.Prime ∧ p ∣ C.frame.modulus := by
  constructor
  · intro h
    exact ⟨C.primes p h, dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero (C.depth p)))
      (Finset.dvd_prod_of_mem C.m h)⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨q,hq,hpq⟩ := hp.prime.exists_mem_finset_dvd (s := C.S) (f := C.m) hd
    have e := (Nat.prime_dvd_prime_iff_eq hp (C.primes q hq)).mp (hp.dvd_of_dvd_pow hpq)
    exact e.symm ▸ hq

theorem stays {x y : ℤ} (h : InClass C.frame x y) (p : ℕ) (hp : p ∈ C.S) :
    C.Stays p x y := by
  have hm : (C.m p:ℤ) ∣ (C.frame.modulus:ℤ) := by
    exact_mod_cast (show C.m p ∣ C.frame.modulus from Finset.dvd_prod_of_mem C.m hp)
  exact ⟨(Int.modEq_iff_dvd.mpr (dvd_trans hm h.1)).symm.trans
      (Int.natCast_modEq_iff.mpr ((C.combine C.rx).property p hp)),
    (Int.modEq_iff_dvd.mpr (dvd_trans hm h.2)).symm.trans
      (Int.natCast_modEq_iff.mpr ((C.combine C.ry).property p hp))⟩

theorem center (p : ℕ) (hp : p ∈ C.S) : C.Stays p C.frame.r₀ C.frame.s₀ :=
  C.stays (by simp [InClass]) p hp

def Count : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ A : Finset (ℤ × ℤ), (∀ z ∈ A,
      (C.u₀ : ℝ) * H < z.1 ∧ (z.1 : ℝ) < C.u₁ * H ∧
      (C.v₀ : ℝ) * H < z.2 ∧ (z.2 : ℝ) < C.v₁ * H ∧
      (∀ p ∈ C.S, C.Stays p z.1 z.2) ∧ Int.gcd z.1 z.2 = 1 ∧
      ∃ q : Slot k → ℕ, (∀ j, (q j).Prime ∧
        V C.forms z.1 z.2 j = ((∏ p ∈ C.S, p ^ C.powers p j : ℕ) : ℤ) * q j) ∧
        Function.Injective q ∧ ∀ j, q j ∉ C.S) ∧
      c * H^2 / (Real.log H)^(k+1) ≤ (A.card : ℝ)

theorem count_of_lower (h : Lower C.frame) : C.Count := by
  obtain ⟨c,hc,T,ht⟩ := h
  refine ⟨c,hc,T,fun H hH => ?_⟩
  obtain ⟨A,hA,hcard⟩ := ht H hH
  refine ⟨A,?_,hcard⟩
  intro z hz
  obtain ⟨⟨a,b,d,e⟩,cl,g,values⟩ := hA z hz
  exact ⟨a,b,d,e,C.stays cl,g,values⟩

structure Box : Prop where
  widths : C.u₀ < C.u₁ ∧ C.v₀ < C.v₁
  closure : ∀ x y : ℝ, (C.u₀:ℝ) ≤ x → x ≤ (C.u₁:ℝ) → (C.v₀:ℝ) ≤ y → y ≤ (C.v₁:ℝ) →
    ∀ j, 0 < V C.forms x y j
  fixed : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y →
    ∀ j, ExactAt p (C.powers p j) (V C.forms x y j)

theorem admissible (h : C.Box) (coords : Coordinates C.forms)
    (reg : Nondegenerate C.forms)
    (pr : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y))
    (out : ∀ p : ℕ, p.Prime → p ∉ C.S → ∃ r s : ℤ, ∀ j, ¬ (p:ℤ) ∣ V C.forms r s j) :
    Admissible C.frame := by
  refine ⟨reg, ?_, h.closure, C.positive, C.support,
    fun p hp => pr p hp _ _ (C.center p hp),
    fun x y hxy p hp => h.fixed p hp x y (C.stays hxy p hp), out⟩
  obtain ⟨i,j,hi,hi',hj,hj'⟩ := coords
  have u : (C.u₀ : ℝ) ≤ C.u₁ := by exact_mod_cast h.widths.1.le
  have v : (C.v₀ : ℝ) ≤ C.v₁ := by exact_mod_cast h.widths.2.le
  have pos := h.closure _ _ le_rfl u le_rfl v
  have hx : (0:ℝ) < C.u₀ := by simpa [V,hi,hi'] using pos (some i)
  have hy : (0:ℝ) < C.v₀ := by simpa [V,hj,hj'] using pos (some j)
  have hu : 0 < C.u₀ := by exact_mod_cast hx
  have hv : 0 < C.v₀ := by exact_mod_cast hy
  exact ⟨hu, h.widths.1, hv, h.widths.2⟩

theorem of_six (K : ℤ) (C : Cosets 4) (hk : 32 ≤ K) (h4 : 4 ∣ K)
    (hf : C.forms = four K 1) (hs : 2 ∈ C.S ∧ 3 ∈ C.S ∧ 5 ∈ C.S)
    (h : C.Box) (hy : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y → ¬ (p:ℤ) ∣ y) :
    SixData K C.frame :=
  ⟨hk, h4, hf, hs, h.widths, h.closure, C.positive, C.support,
   fun p hp => hy p hp _ _ (C.center p hp),
   fun x y hxy p hp => h.fixed p hp x y (C.stays hxy p hp)⟩

end Cosets

/-- Theorem 6.1 with a separate precision and residue pair at each prime. -/
theorem theorem_6_1_cosets_of_general (g : General)
    (K : ℤ) (C : Cosets 4) (hk : 32 ≤ K) (h4 : 4 ∣ K)
    (hf : C.forms = four K 1) (hs : 2 ∈ C.S ∧ 3 ∈ C.S ∧ 5 ∈ C.S)
    (h : C.Box) (hy : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y → ¬ (p:ℤ) ∣ y) :
    C.Count :=
  C.count_of_lower (theorem_6_1_of_general g (Cosets.of_six K C hk h4 hf hs h hy))

end ReciprocalSums.Quantitative
