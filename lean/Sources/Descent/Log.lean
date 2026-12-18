import AstraOrderLocal
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Integral calculation of the normalized logarithm.  L is log(x)/48
on 1+16ℤ₂, defined by the dyadic power limit rather than by a symbolic
logarithm.  The congruence fixes it uniquely to every precision. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
open AstraHilbert

def Log48 (x L : ℤ_[2]) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ_[2], x^(2^n) = 1 + 48*2^n*(L + 2^n*z)

def slope (a : ℤ_[2]) : ℕ → ℤ_[2]
  | 0 => a
  | n+1 => slope a n + 24*2^n*(slope a n)^2

theorem slope_pow (a : ℤ_[2]) (n : ℕ) :
    (1 + 48*a)^(2^n) = 1 + 48*2^n*slope a n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,pow_succ,slope]
    ring

theorem compatible (a : ℤ_[2]) :
    ∃ L : ℤ_[2], ∀ n : ℕ, (2:ℤ_[2])^(n+3) ∣ slope a n-L := by
  let S (n : ℕ) := {x : ℤ_[2] | (2:ℤ_[2])^(n+3) ∣ slope a n - x}
  have hc (n : ℕ) : IsCompact (S n) := by
    have he : S n = Set.range (fun y : ℤ_[2] => slope a n - 2^(n+3)*y) := by
      ext x
      change (∃ y, slope a n - x = 2^(n+3)*y) ↔ (∃ y, slope a n - 2^(n+3)*y = x)
      apply exists_congr;intro y;constructor <;> intro h <;> linear_combination h
    rw [he]
    exact isCompact_range (by fun_prop)
  have hd (n : ℕ) : S (n+1) ⊆ S n := by
    intro x hx
    have h : (2:ℤ_[2])^(n+3) ∣ slope a (n+1) - x :=
      dvd_trans (pow_dvd_pow _ (by omega : n+3 ≤ n+1+3)) hx
    have h' : (2:ℤ_[2])^(n+3) ∣ slope a (n+1) - slope a n := by
      exact ⟨3*(slope a n)^2,by rw [slope,pow_add];ring⟩
    have hs := dvd_sub h h'
    rw [show slope a (n+1)-x-(slope a (n+1)-slope a n) = slope a n-x by abel] at hs
    exact hs
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd (fun n => ⟨slope a n,by change _ ∣ slope a n-slope a n;simp⟩)
    (hc 0) (fun n => (hc n).isClosed)
  exact ⟨x,Set.mem_iInter.mp hx⟩

theorem construct (a : ℤ_[2]) :
    ∃ L, Log48 (1+48*a) L ∧ (2:ℤ_[2]) ∣ a-L := by
  obtain ⟨L,hL⟩ := compatible a
  refine ⟨L,?_,dvd_trans (dvd_pow_self _ (by decide : (0+3:ℕ) ≠ 0)) (hL 0)⟩
  intro n
  obtain ⟨z,hz⟩ := dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+3)) (hL n)
  exact ⟨z,by rw [slope_pow,← hz];ring⟩

variable {x y s t : ℤ_[2]}

theorem Log48.unique (h : Log48 x s) (h' : Log48 x t) : s=t := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨u,hu⟩ := h n
  obtain ⟨v,hv⟩ := h' n
  have he := mul_left_cancel₀ (by norm_num : (48:ℤ_[2])*2^n ≠ 0)
    (add_left_cancel (hu.symm.trans hv))
  apply sub_eq_zero.mp
  rw [← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
    Nat.cast_ofNat]
  exact ⟨v-u,by linear_combination he⟩

theorem Log48.mul (h : Log48 x s) (h' : Log48 y t) : Log48 (x*y) (s+t) := by
  intro n
  obtain ⟨u,hu⟩ := h n
  obtain ⟨v,hv⟩ := h' n
  refine ⟨u+v+48*(s+2^n*u)*(t+2^n*v),?_⟩
  rw [mul_pow,hu,hv];ring

theorem Log48.invert (h : Log48 x s) (h' : x*y=1) : Log48 y (-s) := by
  intro n
  obtain ⟨u,hu⟩ := h n
  have hxy : (1+48*2^n*(s+2^n*u))*y^(2^n)=1 := by
    rw [← hu,← mul_pow,h',one_pow]
  refine ⟨-u + 48*(s+2^n*u)^2*y^(2^n),?_⟩
  linear_combination (1-48*2^n*(s+2^n*u))*hxy

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.construct
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.Log48.unique
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.Log48.mul
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.Log48.invert