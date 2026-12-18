import ReceiverCMTranslate

/-! The arithmetic nonvanishing of the finite tame Eisenstein Euler
product in characteristic zero, for every primitive layer above a
single threshold. The two orientations use the same threshold. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {N n r : ℕ} {K : Type*} [Field K] [CharZero K]
variable (θ : AddChar (ZMod (2^n)) K)

def threshold (N : ℕ) (b : ℕ → ℤ_[2]) := ∑ r ∈ tame N, (b r).valuation

def eisA (K : Type*) [Field K] (r : ℕ) : K := ((r:K)+1)/r

def eisB (K : Type*) [Field K] (r : ℕ) : K := 1/(r:K)

theorem red_ne {t : ℤ_[2]} (ht : t ≠ 0) (hn : t.valuation < n) :
    red n t ≠ 0 := by
  intro h
  obtain ⟨y,hy⟩ := (red_zero n t).mp h
  have hy' : y≠0 := by intro hz;rw [hz,mul_zero] at hy;exact ht hy
  have hv : (2:ℤ_[2]).valuation = 1 := by simpa using (PadicInt.valuation_p (p:=2))
  rw [hy,PadicInt.valuation_mul (pow_ne_zero _ (by norm_num)) hy',
    PadicInt.valuation_pow,hv,mul_one] at hn
  omega

theorem eis_ne {x : ZMod (2^n)} (hr : 1<r) (hx : x ≠ 0) (ht : θ.IsPrimitive) :
    factor (θ x) (eisA K r) (eisB K r) ≠ 0 := by
  have hr₀ : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₁ : 1-θ x≠0 := sub_ne_zero.mpr
    (fun h => hx ((AddChar.IsPrimitive.zmod_char_eq_one_iff _ ht _).mp h.symm))
  have h₂ : (r:K) - θ x ≠ 0 := by
    intro he
    have hh : (↑(r^(2^n):ℕ):K) = 1 := by
      rw [Nat.cast_pow,sub_eq_zero.mp he,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
        ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
    exact (one_lt_pow₀ hr (by positivity : 2^n ≠ 0)).ne'
      (Nat.cast_injective (R:=K) (hh.trans Nat.cast_one.symm))
  rw [show factor (θ x) (eisA K r) (eisB K r) = (1-θ x)*((r:K)-θ x)/r by
    unfold factor eisA eisB; field_simp; ring]
  exact div_ne_zero (mul_ne_zero h₁ h₂) hr₀

def Eulers (N : ℕ) (b : ℕ → ℤ_[2]) (u v : ℕ → K) : K :=
  ∏ r ∈ tame N, factor (θ (red n (b r))) (u r) (v r)

theorem eulers_ne {b c : ℕ → ℤ_[2]} (hc : ∀ r ∈ tame N, c r = b r ∨ c r = -b r)
    (hb : ∀ r ∈ tame N, b r ≠ 0) (hn : threshold N b < n) (ht : θ.IsPrimitive) :
    Eulers θ N c (eisA K) (eisB K) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  have h := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1
  apply eis_ne θ h.one_lt _ ht
  have hs := red_ne (hb r hr)
    (lt_of_le_of_lt (Finset.single_le_sum (f:=fun i => (b i).valuation)
      (fun _ _ => Nat.zero_le _) hr) hn)
  rcases hc r hr with e|e
  · rwa [e]
  · rwa [e,map_neg,neg_ne_zero]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.eis_ne
#print axioms DotsCurve.Center.Receiver.CM.Tate.eulers_ne