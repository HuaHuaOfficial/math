import ReceiverTateNorm
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Finite Fourier transform on the genuine primitive dyadic orbit.
The local character and its primitivity come from the computed digit,
not a primitive-character hypothesis on a separate orbit. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
abbrev R (n : ℕ) := ZMod (2^(n+2))
variable {n : ℕ} {K : Type*} [Field K]
variable (θ : AddChar (ZMod (2^n)) K) (ψ : AddChar (R n) K)

def char (u : U n) : K := θ (-Dyadic.digit n u)

theorem char_mul (u v : U n) : char θ (u*v) = char θ u*char θ v := by
  rw [char,digit_mul,neg_add,AddChar.map_add_eq_mul];rfl

theorem char_flip (hn : 0<n) (ht : θ.IsPrimitive) : char θ (flip n) ≠ 1 := by
  rw [char,Ne,AddChar.IsPrimitive.zmod_char_eq_one_iff _ ht,neg_eq_zero]
  exact flip_digit hn

theorem nonunit {x : R n} (hx : ¬ IsUnit x) : x*(flip n : R n) = x := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a:R n) = x := ⟨x.val,ZMod.natCast_zmod_val x⟩
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (show 0<n+2 by omega),
    not_not] at hx
  obtain ⟨t,rfl⟩ := hx
  change (((2*t:ℕ):R n))*red (n+2) (1+2^(n+1)) = _
  rw [← map_natCast (red (n+2)),← map_mul,← sub_eq_zero,← map_sub,red_zero]
  exact ⟨t,by push_cast; ring⟩

def kernel (x : R n) : K := ∑ u : U n, char θ u * ψ (x*(u:R n))

theorem change_var (x : R n) (a : U n) :
    char θ a * kernel θ ψ (x*a) = kernel θ ψ x := by
  unfold kernel
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft a) (fun u : U n => char θ u * ψ (x*u)))
  refine Finset.sum_congr rfl (fun u _ => ?_)
  change _ = char θ (a*u) * ψ (x*(↑(a*u):R n))
  rw [char_mul,Units.val_mul,mul_assoc,mul_assoc]

def invChar (x : R n) : K :=
  if hx : IsUnit x then θ (Dyadic.digit n hx.unit) else 0

theorem support (hn : 0<n) (ht : θ.IsPrimitive) (x : R n) :
    kernel θ ψ x = kernel θ ψ 1 * invChar θ x := by
  unfold invChar; split_ifs with hx
  · have h := change_var θ ψ 1 hx.unit
    rw [one_mul,IsUnit.unit_spec] at h
    rw [← h,mul_comm _ (θ _),← mul_assoc,char,← AddChar.map_add_eq_mul,
      add_neg_cancel,AddChar.map_zero_eq_one,one_mul]
  · have h := change_var θ ψ x (flip n)
    rw [nonunit hx,← sub_eq_zero,← sub_one_mul] at h
    rw [mul_zero]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (char_flip θ hn ht))

theorem invert (hz : ψ.IsPrimitive) (u : U n) :
    (∑ x : R n, kernel θ ψ x * ψ (-(x*(u:R n)))) =
      Fintype.card (R n)*char θ u := by
  unfold kernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (y : U n) :
      (∑ x : R n, char θ y * ψ (x*(y:R n)) * ψ (-(x*(u:R n)))) =
      char θ y * if y=u then (Fintype.card (R n):K) else 0 := by
    simp_rw [mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
    rw [← Finset.mul_sum,AddChar.sum_mulShift _ hz]
    simp only [sub_eq_zero,Units.val_inj,Nat.cast_ite,Nat.cast_zero]
  simp_rw [h]
  simp [mul_comm]

theorem gauss_ne [CharZero K] (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive) :
    kernel θ ψ 1 ≠ 0 := by
  intro h
  have hb := invert θ ψ hz 1
  have hd : Dyadic.digit n 1=0 := (digit_kernel _ _).mpr (.inl rfl)
  have hv (x : R n) : kernel θ ψ x=0 := by rw [support θ ψ hn ht,h,zero_mul]
  simp only [hv,zero_mul,Finset.sum_const_zero,
    char,hd,neg_zero,AddChar.map_zero_eq_one,mul_one] at hb
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card (R n):K)≠0) hb.symm

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.support
#print axioms DotsCurve.Center.Receiver.CM.Tate.invert
#print axioms DotsCurve.Center.Receiver.CM.Tate.gauss_ne