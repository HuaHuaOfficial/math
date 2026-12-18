import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary private primes for H-Ex22.  Only the first two even
    coefficients of the integer polynomial are needed to find a fresh
    prime.  The lift is one step and does not use completion. -/
namespace DotsLift.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 750000

/-- Every finite forbidden list is encoded in the nonzero product W. -/
theorem private_prime {c d W : ℤ} (hc : c ≠ 0) (hd : d ≠ 0) (hW : W ≠ 0)
    (f : ℤ → ℤ) (h : ∀ x, ∃ z, f x = c+x^2*(d+x^2*z)) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ 43 < p ∧ ¬ (p:ℤ) ∣ W ∧ (p:ℤ) ∣ f x := by
  let M : ℤ := W * (Nat.factorial 43:ℤ)
  have hM : M ≠ 0 := mul_ne_zero hW (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _))
  let x := 4*M*c*d
  obtain ⟨z,hz⟩ := h x
  let h₀ := 1+4*(4*M^2*c^2*d*z)
  have hn : h₀ ≠ 0 := by dsimp [h₀]; omega
  let Y := M*(4*M*c*d^3*h₀)
  have hY : Y ≠ 0 := mul_ne_zero hM (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hM) hc) (pow_ne_zero _ hd)) hn)
  let Q := 1+4*Y
  have hQ : Q.natAbs ≠ 1 := by
    intro he
    have ha := Int.natAbs_eq Q
    rw [he] at ha
    dsimp [Q] at ha
    omega
  obtain ⟨p,hp,hpQ⟩ := Nat.exists_prime_and_dvd hQ
  have hdv : (p:ℤ) ∣ Q := Int.natCast_dvd.mpr hpQ
  have hM' : ¬ (p:ℤ) ∣ M := by
    intro hpm
    have hz' : (p:ℤ) ∣ 4*Y := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpm _) _
    have ho : (p:ℤ) ∣ 1 := by
      simpa only [Q,add_sub_cancel_right] using dvd_sub hdv hz'
    exact hp.not_dvd_one (by exact_mod_cast ho)
  have ht : 43 < p := by
    apply lt_of_not_ge
    intro hf
    have hpf : (p:ℤ) ∣ (Nat.factorial 43:ℤ) := by
      exact_mod_cast hp.dvd_factorial.mpr hf
    exact hM' (dvd_mul_of_dvd_right hpf _)
  refine ⟨p,x,hp,ht,fun hpW => hM' (dvd_mul_of_dvd_left hpW _),?_⟩
  have heq : f x = c*Q := by
    rw [hz]
    dsimp [Q,Y,h₀,x]
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right hdv _

/-- At a simple root either x or x+p has exact valuation one. -/
theorem lift_once {p : ℕ} (hp : p.Prime) {f : ℤ → ℤ} {x d : ℤ}
    (h : (p:ℤ) ∣ f x) (hd : ¬ (p:ℤ) ∣ d)
    (ht : ∃ z : ℤ, f (x+p) = f x+p*d+(p:ℤ)^2*z) :
    ∃ y : ℤ, (p:ℤ) ∣ f y ∧ ¬ (p:ℤ)^2 ∣ f y := by
  by_cases h₂ : (p:ℤ)^2 ∣ f x
  · obtain ⟨z,hz⟩ := ht
    refine ⟨x+p,?_,?_⟩
    · rw [hz]
      exact dvd_add (dvd_add h (dvd_mul_right _ _))
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    · intro he
      have hdv := dvd_sub (dvd_sub he (dvd_mul_right ((p:ℤ)^2) z)) h₂
      have heq : f (x+p)-(p:ℤ)^2*z-f x = p*d := by rw [hz]; ring
      rw [heq,pow_two] at hdv
      exact hd (Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hp.ne_zero) hdv)
  · exact ⟨x,h,h₂⟩

/-- An extendible progression, with second coordinate anchored at 4. -/
def Ladder (R : ℤ → ℤ → Prop) : Prop :=
  ∃ (m : ℕ) (a₀ : ℤ), 0 < m ∧
    ∀ a b : ℤ, a ≡ a₀ [ZMOD m] → b ≡ 4 [ZMOD m] → R a b

theorem Ladder.step {R : ℤ → ℤ → Prop} (h : Ladder R)
    {S : ℕ → ℤ → ℤ → Prop}
    (hS : ∀ W : ℤ, W ≠ 0 → ∃ (p : ℕ) (x : ℤ),
      p.Prime ∧ ¬ (p:ℤ) ∣ W ∧
      ∀ a b : ℤ, a ≡ x [ZMOD (p:ℤ)^2] → b ≡ 4 [ZMOD (p:ℤ)^2] → S p a b) :
    ∃ p, Ladder (fun a b => R a b ∧ S p a b) := by
  obtain ⟨m,a₀,hm,hR⟩ := h
  obtain ⟨p,x,hp,hpm,hS'⟩ := hS m (Int.natCast_ne_zero.mpr hm.ne')
  have hco : Nat.Coprime m (p^2) :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => hpm (Int.natCast_dvd_natCast.mpr hd))).symm.pow_right _
  obtain ⟨y,hy⟩ := Int.mod_coprime hco
  rw [Nat.cast_pow] at hy
  let z := a₀+(m:ℤ)*y*(x-a₀)
  have hz : z ≡ a₀ [ZMOD m] :=
    Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hz' : z ≡ x [ZMOD (p:ℤ)^2] := by
    have he := (hy.mul_right (x-a₀)).add_left a₀
    rw [show a₀+1*(x-a₀)=x by ring] at he
    exact he
  refine ⟨p,m*p^2,z,mul_pos hm (pow_pos hp.pos _),?_⟩
  intro a b ha hb
  rw [Nat.cast_mul,Nat.cast_pow] at ha hb
  have hm' : (m:ℤ) ∣ (m:ℤ)*p^2 := dvd_mul_right _ _
  have hp' : (p:ℤ)^2 ∣ (m:ℤ)*p^2 := dvd_mul_left _ _
  exact ⟨hR a b ((ha.of_dvd hm').trans hz) (hb.of_dvd hm'),
    hS' a b ((ha.of_dvd hp').trans hz') (hb.of_dvd hp')⟩

/-- A single high odd part handles all prescribed old divisibilities. -/
def Base (W a b : ℤ) : Prop :=
  a % 2 = 1 ∧ b % 8 = 4 ∧ ∃ h : ℕ, W ∣ (2:ℤ)^h*a

theorem base_ladder {W : ℤ} (hw : W ≠ 0) : Ladder (Base W) := by
  obtain ⟨h,d,ho,hd⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hw)
  have hd0 : 0 < d := by obtain ⟨k,hk⟩ := ho; omega
  refine ⟨8*d,d,mul_pos (by decide) hd0,?_⟩
  intro a b ha hb
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha hb
  have h₂ : (2:ℤ) ∣ 8*d := dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 8) _
  have ha' := (ha.of_dvd h₂).eq
  have ha8 := (hb.of_dvd (dvd_mul_right (8:ℤ) (d:ℤ))).eq
  have ha₀ := (ha.of_dvd (dvd_mul_left (d:ℤ) (8:ℤ))).dvd_iff.mpr (dvd_refl _)
  refine ⟨?_,by change b%8=4%8 at ha8; omega,h,?_⟩
  · obtain ⟨k,hk⟩ := ho
    omega
  · have hh : W ∣ (2:ℤ)^h*(d:ℤ) := by
      have h₀ := Int.dvd_natAbs.mpr (dvd_refl W)
      rw [hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₀
      exact h₀
    exact hh.trans (mul_dvd_mul_left _ ha₀)

theorem Base.odd_prime {W a b : ℤ} (hw : Base W a b) (p : ℕ)
    (hp : p.Prime) (hp' : p ≠ 2) (hd : (p:ℤ) ∣ W) : (p:ℤ) ∣ a := by
  obtain ⟨_,_,h,hh⟩ := hw
  have hpi := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd (hd.trans hh) with h₂|ha
  · have hp₂ : p ∣ 2 := by exact_mod_cast hpi.dvd_of_dvd_pow h₂
    exact (hp' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp₂)).elim
  · exact ha

#print axioms private_prime
#print axioms lift_once
#print axioms Ladder.step
#print axioms base_ladder
#print axioms Base.odd_prime
end DotsLift.CrossPrime.Prepare
