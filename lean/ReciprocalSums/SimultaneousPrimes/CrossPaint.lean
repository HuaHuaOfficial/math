import ReciprocalSums.SimultaneousPrimes.CrossEuclid
import ReciprocalSums.SimultaneousPrimes.CrossSeparate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One use of Schur followed by a simple-root lift, with congruences
on both coordinates. Exact exponents refer to the actual numerator,
not to a rescaled polynomial. -/
namespace ReciprocalSums.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Dyed (A D : ℤ) (i : Ink) (p : ℕ) (a b : ℤ) : Prop :=
  p.Prime ∧ 43 < p ∧
  ((p:ℤ) ∣ amp a i * core A D a b i ∧ ¬ (p:ℤ)^2 ∣ amp a i * core A D a b i) ∧
  ¬ (p:ℤ) ∣ shield A D a b i

private theorem euclid {A D W : ℤ} (hD : 0 < D) (hK : 25*D < A) (hw : W ≠ 0) (i : Ink) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ 43 < p ∧ ¬ (p:ℤ) ∣ W ∧ (p:ℤ) ∣ core A D x 4 i := by
  cases i with
  | B =>
    refine private_prime (c:=16) (d:= -1) (by decide) (by decide) hw
      (fun x => core A D x 4 .B) ?_
    intro x
    exact ⟨0,by simp only [core,boxB]; ring⟩
  | J =>
    refine private_prime (c:= -256*D) (d:=16*(A-3*D)) (by omega) (by omega) hw
      (fun x => core A D x 4 .J) ?_
    intro x
    exact ⟨-A,by simp only [core,boxJ,boxC,boxB]; ring⟩
  | I =>
    refine private_prime (c:=16*(A-D)) (d:= -(A+3*D)) (by omega) (by omega) hw
      (fun x => core A D x 4 .I) ?_
    intro x
    exact ⟨0,by simp only [core,boxI,boxC,boxB]; ring⟩
  | H =>
    refine private_prime (c:=16*(A-5*D)) (d:= -(A-D)) (by omega) (by omega) hw
      (fun x => core A D x 4 .H) ?_
    intro x
    exact ⟨0,by simp only [core,boxH,boxB]; ring⟩
  | rad =>
    have h₉ : 0 < A-9*D := by omega
    refine private_prime (c:= -262144*D*(A-9*D)) (d:=16384*D*(A-9*D))
      (mul_ne_zero (mul_ne_zero (by decide) hD.ne') h₉.ne') (by positivity) hw
      (fun x => core A D x 4 .rad) ?_
    intro x
    refine ⟨256*A^2-1536*A*D+5376*D^2+
      x^2*(-32*(A-D)*(A-3*D)+x^2*(A-D)^2),?_⟩
    simp only [core,boxR,boxL,boxB]
    ring

private def tau (x p h₂ h₄ h₆ h₈ : ℤ) : ℤ :=
  h₂ + h₄*(6*x^2+4*x*p+p^2) +
  h₆*(15*x^4+20*x^3*p+15*x^2*p^2+6*x*p^3+p^4) +
  h₈*(28*x^6+56*x^5*p+70*x^4*p^2+56*x^3*p^3+28*x^2*p^4+8*x*p^5+p^6)

private theorem taylor (A D x p : ℤ) (i : Ink) :
    ∃ z : ℤ, core A D (x+p) 4 i = core A D x 4 i+p*tang A D x 4 i+p^2*z := by
  cases i with
  | B => exact ⟨-1,by simp only [core,tang,boxB]; ring⟩
  | J =>
    refine ⟨tau x p (16*(A-3*D)) (-A) 0 0,?_⟩
    simp only [core,tang,boxJ,boxB,boxC,tau]
    ring
  | I => exact ⟨-(A+3*D),by simp only [core,tang,boxI,boxB,boxC]; ring⟩
  | H => exact ⟨-(A-D),by simp only [core,tang,boxH,boxB]; ring⟩
  | rad =>
    refine ⟨tau x p (16384*D*(A-9*D)) (256*A^2-1536*A*D+5376*D^2)
      (-32*(A-D)*(A-3*D)) ((A-D)^2),?_⟩
    simp only [core,tang,boxR,boxL,boxB,tau]
    ring

private theorem root_integral {A D x b : ℤ} {i : Ink} {p : ℕ} (hp : p.Prime)
    (hf : ¬ (p:ℤ) ∣ fence A D) (hb : ¬ (p:ℤ) ∣ b) (hr : (p:ℤ) ∣ core A D x b i) :
    (¬ (p:ℤ) ∣ amp x i) ∧ (¬ (p:ℤ) ∣ shield A D x b i) ∧ ¬ (p:ℤ) ∣ tang A D x b i := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hf hb hr ⊢
  have hfe : fence (A:ZMod p) D ≠ 0 := by
    simpa only [fence,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using hf
  have hro : core (A:ZMod p) D x b i = 0 := by
    cases i <;> simpa only [core,boxB,boxC,boxJ,boxI,boxH,boxR,boxL,
      Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] using hr
  have h := simple_root hfe hb hro
  cases i <;> simpa only [amp,shield,core,tang,boxB,boxC,boxJ,boxI,boxH,boxL,
    Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
      using h

private theorem multiply_exact {a t : ℤ} {p : ℕ} (hp : p.Prime)
    (ha : ¬ (p:ℤ) ∣ a) (ht : (p:ℤ) ∣ t) (he : ¬ (p:ℤ)^2 ∣ t) :
    (p:ℤ) ∣ a*t ∧ ¬ (p:ℤ)^2 ∣ a*t := by
  refine ⟨dvd_mul_of_dvd_right ht _,?_⟩
  obtain ⟨c,hc⟩ := ht
  intro hn
  rw [hc,mul_left_comm,pow_two] at hn
  have hh : (p:ℤ) ∣ a*c := Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hp.ne_zero) hn
  have hc' := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh).resolve_left ha
  rw [hc,pow_two] at he
  exact he (mul_dvd_mul_left _ hc')

private theorem congr_core {A D x y b m : ℤ} {i : Ink}
    (ha : x ≡ y [ZMOD m]) (hb : b ≡ 4 [ZMOD m]) :
    core A D x b i ≡ core A D y 4 i [ZMOD m] := by
  cases i <;> simp only [core,boxB,boxC,boxJ,boxI,boxH,boxR,boxL] <;> gcongr

theorem dye {A D : ℤ} (hD : 0 < D) (hK : 25*D < A) (i : Ink) (W : ℤ) (hW : W ≠ 0) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ W ∧
    ∀ a b : ℤ, a ≡ x [ZMOD (p:ℤ)^2] → b ≡ 4 [ZMOD (p:ℤ)^2] → Dyed A D i p a b := by
  have hf : fence A D ≠ 0 := by
    simp only [fence,mul_ne_zero_iff]
    repeat' first | constructor | omega
  obtain ⟨p,x,hp,h43,hex,hd⟩ := euclid hD hK (mul_ne_zero hW hf) i
  have hpn : ¬ (p:ℤ) ∣ fence A D := fun h => hex (dvd_mul_of_dvd_right h _)
  have hp4 : ¬ (p:ℤ) ∣ 4 := by
    intro he
    have h : p ∣ 4 := by exact_mod_cast he
    have := Nat.le_of_dvd (by decide) h
    omega
  have hder := (root_integral hp hpn hp4 hd).2.2
  obtain ⟨y,hy,hy'⟩ := lift_once hp (f:=fun z => core A D z 4 i) (x:=x) hd hder
    (taylor A D x p i)
  refine ⟨p,y,hp,fun h => hex (dvd_mul_of_dvd_left h _),?_⟩
  intro a b ha hb
  have hp₂ : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ (by decide)
  have hh := congr_core (i:=i) (A:=A) (D:=D) ha hb
  have hh' := (hh.of_dvd hp₂).dvd_iff.mpr hy
  have hb' : ¬ (p:ℤ) ∣ b := fun ht => hp4 ((hb.of_dvd hp₂).dvd_iff.mp ht)
  obtain ⟨hamp,hsh,_⟩ := root_integral hp hpn hb' hh'
  exact ⟨hp,h43,multiply_exact hp hamp hh' (fun h => hy' (hh.dvd_iff.mp h)),hsh⟩

end ReciprocalSums.CrossPrime.Prepare
