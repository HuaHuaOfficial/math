import RootCharGaussian
import RootCharSupport

/-! Genuine rational quadratic-character tests, with no class field or
unramified-extension classification supplied as an assumption. -/
noncomputable section
open scoped Classical NumberField
namespace G5.RootChar
open G5.AstraFrob

theorem Represents.not_flip {φ : BitChar} {n : ℤ} {r : ZI}
    (hr : Represents φ n r) (hn : n≠0) {σ : GI} (hσ : φ σ=1) : σ • r≠ -r := by
  intro h
  exact neg_root_ne (root_ne_zero hn hr.1) (h.symm.trans ((hr.2 σ).mp hσ))

theorem unramified_trivial (φ : BitChar) (hφ : Continuous φ)
    (hu : ∀ p : ℕ,p.Prime → ∀ σ : GI,AtInertia p σ → φ σ=1) :
    ∀ σ : GI,φ σ=1 := by
  by_cases h0 : ∀ σ : GI,φ σ=1
  · exact h0
  push Not at h0
  obtain ⟨τ,hτ⟩ := h0
  obtain ⟨n,hn,hs,hS,r,hr⟩ := finite_support φ hφ ∅ (fun p hp _ ↦ hu p hp)
  have hd : n.natAbs∣1 := DotsParity.dvd_support hs (fun p hp hd ↦
    False.elim (by simpa using hS p hp hd))
  rcases natAbs_cases (Nat.dvd_one.mp hd) with he|he
  · norm_num at he
    subst n
    exact hr.one
  · norm_num at he
    subst n
    obtain ⟨σ,hσ,he⟩ := gaussian_inertia (by simpa using hr.1) (hr.flip hτ)
    exact False.elim (hr.not_flip hn (hu 2 Nat.prime_two σ hσ) he)

theorem odd_tests_trivial (φ : BitChar) (hφ : Continuous φ)
    (hu : ∀ p : ℕ,p.Prime → ¬p∣2 → ∀ σ : GI,AtInertia p σ → φ σ=1)
    (c g : GI) (i z : ZI) (hi : i^2= -1) (hz : z^2=2)
    (hci : c • i= -i) (hc : φ c=1)
    (hgz : g • z= -z) (hgi : g • i=i) (hg : φ g=1) :
    ∀ σ : GI,φ σ=1 := by
  obtain ⟨n,hn,hs,hS,r,hr⟩ := finite_support φ hφ {2} (by
    intro p hp hps
    have hp2 : p≠2 := by simpa using hps
    exact hu p hp (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2))
  have hd : n.natAbs∣2 := DotsParity.dvd_support hs (fun p hp hd ↦ by
    have hh : p=2 := by simpa using hS p hp hd
    rw [hh])
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1|h2
  · rcases natAbs_cases h1 with he|he
    · norm_num at he
      subst n
      exact hr.one
    · norm_num at he
      subst n
      exact False.elim (hr.not_flip hn hc
        (same_square_flip (by rw [hr.1,hi];norm_num) hci))
  · rcases natAbs_cases h2 with he|he
    · norm_num at he
      subst n
      exact False.elim (hr.not_flip hn hg
        (same_square_flip (by rw [hr.1,hz];norm_num) hgz))
    · norm_num at he
      subst n
      have he : r^2=(i*z)^2 := by rw [hr.1,mul_pow,hi,hz];norm_num
      have hflip : g • (i*z)= -(i*z) := by rw [i_mul,hgi,hgz,mul_neg]
      exact False.elim (hr.not_flip hn hg (same_square_flip he hflip))

theorem one_prime_test_trivial (φ : BitChar) (hφ : Continuous φ)
    {d : ℕ} (hd : d.Prime) (hd2 : ¬d∣2)
    (hu : ∀ p : ℕ,p.Prime → p≠d → ∀ σ : GI,AtInertia p σ → φ σ=1)
    (q : ZI) (hq : q^2=(d:ZI)) (σ₀ : GI) (hσ₀ : AtInertia d σ₀)
    (hqflip : σ₀ • q= -q) (hφσ : φ σ₀=1) : ∀ σ : GI,φ σ=1 := by
  by_cases h0 : ∀ σ : GI,φ σ=1
  · exact h0
  push Not at h0
  obtain ⟨τ,hτ⟩ := h0
  obtain ⟨n,hn,hs,hS,r,hr⟩ := finite_support φ hφ {d}
    (fun p hp hpd ↦ hu p hp (by simpa using hpd))
  have hdvd : n.natAbs∣d := DotsParity.dvd_support hs (fun p hp hpn ↦ by
    have hh : p=d := by simpa using hS p hp hpn
    rw [hh])
  rcases (Nat.dvd_prime hd).mp hdvd with h1|h2
  · rcases natAbs_cases h1 with he|he
    · norm_num at he
      subst n
      exact hr.one
    · norm_num at he
      subst n
      obtain ⟨σ,hσ,he⟩ := gaussian_inertia (by simpa using hr.1) (hr.flip hτ)
      have hdne : 2≠d := by intro he;subst d;exact hd2 (dvd_refl _)
      exact False.elim (hr.not_flip hn (hu 2 Nat.prime_two hdne σ hσ) he)
  · rcases natAbs_cases h2 with he|he
    · subst n
      exact False.elim (hr.not_flip hn hφσ
        (same_square_flip (by rw [hr.1,hq];simp) hqflip))
    · subst n
      obtain ⟨i,hi'⟩ := exists_int_root (-1)
      have hi : i^2= -1 := by simpa using hi'
      have hi4 : i^(2^2:ℕ)=1 := by
        change i^4=1
        rw [show (4:ℕ)=2*2 by decide,pow_mul,hi]
        norm_num
      have hfix : σ₀ • i=i := hσ₀.cyclotomic hd2 2 hi4
      have he : r^2=(i*q)^2 := by rw [hr.1,mul_pow,hi,hq];simp
      have hflip : σ₀ • (i*q)= -(i*q) := by rw [i_mul,hfix,hqflip,mul_neg]
      exact False.elim (hr.not_flip hn hφσ (same_square_flip he hflip))

end G5.RootChar
#print axioms G5.RootChar.unramified_trivial
#print axioms G5.RootChar.odd_tests_trivial
#print axioms G5.RootChar.one_prime_test_trivial
