import ReciprocalSums.Ramification.Frob
import ReciprocalSums.Frobenius.FrobFixed

/-! In a finite abelian dyadic quotient an inertia element has order
    dividing p−1. The last possible nontrivial element is an involution,
    which would have a nonzero anti-invariant algebraic integer. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
open NumberField ReciprocalSums.Frobenius
variable {K k : Type*} [Field K] [NumberField K] [Field k]
    {p : ℕ} {ρ : 𝓞 K →+* k} {σ τ : K ≃ₐ[ℚ] K}

theorem iterate_int (σ : K ≃ₐ[ℚ] K) (n : ℕ) (x : 𝓞 K) :
    (sigmaInt σ).toRingHom^[n] x=sigmaInt (σ^n) x := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    rfl

theorem periodic_int (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    ∃ n : ℕ, (sigmaInt σ).toRingHom^[n+1] x=x := by
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  cases n with
  | zero => omega
  | succ n => exact ⟨n,by rw [iterate_int,he];rfl⟩

theorem anti_integer (σ : K ≃ₐ[ℚ] K) (hs : σ^2=1) (hne : σ≠1) :
    ∃ x : 𝓞 K, x≠0 ∧ sigmaInt σ x= -x := by
  obtain ⟨y,hy⟩ := exists_moved σ hne
  exact ⟨sigmaInt σ y-y,sub_ne_zero.mpr hy,by rw [map_sub,int_square σ hs,neg_sub]⟩

theorem finite_tame (hp : 0<p) (h2 : (2:k)≠0)
    (hf : ∀ x, ρ (sigmaInt σ x)=ρ x^p) (hg : ∀ x, ρ (sigmaInt τ x)=ρ x)
    (hc : σ*τ=τ*σ) {n : ℕ} (hn : τ^(2^n:ℕ)=1) : τ^(p-1)=1 := by
  have hpow : ∀ n : ℕ, (τ^(p-1))^(2^n:ℕ)=1 → τ^(p-1)=1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      apply ih
      rw [pow_succ,pow_mul] at h
      by_contra hne
      obtain ⟨x,hx,he⟩ := anti_integer _ h hne
      rw [←pow_mul] at he
      have hc' : sigmaInt σ (sigmaInt τ x)=sigmaInt τ (sigmaInt σ x) := by
        change sigmaInt (σ*τ) x=sigmaInt (τ*σ) x
        rw [hc]
      obtain ⟨a,ha⟩ := periodic_int σ x
      obtain ⟨b,hb⟩ := periodic_int τ x
      have hu := tame_one (f:=(sigmaInt σ).toRingHom) (g:=(sigmaInt τ).toRingHom)
        hx hp hf hg hc' ha hb (2^m)
      rw [iterate_int,he] at hu
      have hv : Ratio ρ x (-x) (-1) := ⟨1,-1,by simp,by simp,by simp⟩
      have eq := hu.unique hx hv
      apply h2
      linear_combination eq
  apply hpow n
  rw [←pow_mul,mul_comm,pow_mul,hn,one_pow]

end ReciprocalSums.TameRamification
