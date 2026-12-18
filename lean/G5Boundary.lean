/-
The reciprocal-sum threshold. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The lower bound and the line N = 2 are unconditional. The upper bound takes
PointInput as an argument. This file proves no existence theorem for that input.
The paper supplies PointInput through its separate density argument.
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose

/-
Four-variable obstruction for the reciprocal-sum problem
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Theorem of A. Bremner and Tho Nguyen Xuan, doi:10.1142/S1793042118500768,
in the range needed here. This elementary implementation uses the Jacobi
symbol and a reduced two-variable pair. See four_jacobi.md for a proof.
The original obstruction is used by the paper entry.
-/


set_option autoImplicit false

/-! ## QuadraticSign -/

/- A prime-by-prime form of quadratic reciprocity. -/
namespace Reciprocal
open scoped NumberTheorySymbols

private theorem jacobi_primes_right (a : ℤ) (b : ℕ) (hb : b ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ b → J(a | p) = 1) :
    J(a | b) = 1 := by
  induction b using Nat.recOnMul with
  | zero => exact (hb rfl).elim
  | one => exact jacobiSym.one_right a
  | prime p h => exact hp p h (dvd_refl p)
  | mul i j hi hj =>
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hb
    rw [jacobiSym.mul_right' _ h₁ h₂,
        hi h₁ (fun p h d => hp p h (dvd_mul_of_dvd_left d _)),
        hj h₂ (fun p h d => hp p h (dvd_mul_of_dvd_right d _)), one_mul]

private theorem jacobi_primes_left (d r : ℕ) (hr : r ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ r → J((p : ℤ) | d) = 1) :
    J((r : ℤ) | d) = 1 := by
  induction r using Nat.recOnMul with
  | zero => exact (hr rfl).elim
  | one => rw [Nat.cast_one, jacobiSym.one_left]
  | prime p h => exact hp p h (dvd_refl p)
  | mul i j hi hj =>
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hr
    rw [Nat.cast_mul, jacobiSym.mul_left,
        hi h₁ (fun p h q => hp p h (dvd_mul_of_dvd_left q _)),
        hj h₂ (fun p h q => hp p h (dvd_mul_of_dvd_right q _)), one_mul]

/-- Nonzero square in the residue field, phrased without a field assumption. -/
def Res (p : ℕ) (a : ZMod p) : Prop := a ≠ 0 ∧ IsSquare a

private theorem jacobi_res (a : ℤ) (p : ℕ) (hp : p.Prime)
    (h : Res p (a : ZMod p)) : J(a | p) = 1 := by
  let _inst : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff p h.1).mpr h.2

/-- The sign obstruction used for the negative auxiliary point. -/
theorem jacobi_obstruction (d r : ℕ) (hd : d % 8 = 7) (hr : 0 < r)
    (hrd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r → Res p (-(d : ZMod p)))
    (hdr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ d → Res p (-(r : ZMod p))) :
    False := by
  have hd2 : d % 2 = 1 := by omega
  have hd4 : d % 4 = 3 := by omega
  have hdo := Nat.odd_iff.mpr hd2
  have h1 : J(-(r : ℤ) | d) = 1 := by
    apply jacobi_primes_right _ _ (by omega)
    intro p hp hpd
    apply jacobi_res _ p hp
    push_cast
    exact hdr p hp (by rintro rfl; omega) hpd
  have h2 : J((r : ℤ) | d) = 1 := by
    apply jacobi_primes_left _ _ hr.ne'
    intro p hp hpr
    by_cases q : p = 2
    · subst p
      rw [Nat.cast_ofNat, jacobiSym.at_two hdo, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hd, hd2]
    have hpo := hp.odd_of_ne_two q
    have hp2 := Nat.odd_iff.mp hpo
    have hx : J(-(d : ℤ) | p) = 1 := by
      apply jacobi_res _ p hp
      push_cast
      exact hrd p hp q hpr
    rw [jacobiSym.neg _ hpo] at hx
    rw [← jacobiSym.quadratic_reciprocity_if hp2 hd2]
    rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul] at hx
      simpa [h] using hx
    · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul] at hx
      simpa [h, hd4] using hx
  rw [jacobiSym.neg _ hdo, ZMod.χ₄_nat_three_mod_four hd4, h2] at h1
  norm_num at h1

end Reciprocal

/-! ## AuxLocal -/

/- The arithmetic core does not use local fields or elliptic curves. -/
namespace Reciprocal

variable {p : ℕ}

private theorem coprime_mod {a b : ℕ} (hab : Nat.Coprime a b) (hp : p.Prime) :
    (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
  by_contra! h
  have ha := (ZMod.natCast_eq_zero_iff a p).mp h.1
  have hb := (ZMod.natCast_eq_zero_iff b p).mp h.2
  have hd := Nat.dvd_gcd ha hb
  rw [hab.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

private theorem two_ne_zero (hp : p.Prime) (hne : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 2 := fun f => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp f)
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

private theorem res_sq [Fact p.Prime] (a b : ZMod p) (hb : b ≠ 0) (he : a = b^2) :
    Res p a := by
  rw [he, pow_two]
  exact ⟨mul_ne_zero hb hb, b, rfl⟩

private theorem res_cancel [Fact p.Prime] (a b c : ZMod p) (hc : c ≠ 0)
    (he : a * b^2 = c^2) : Res p a := by
  have hb : b ≠ 0 := by
    intro h
    have hf := pow_ne_zero 2 hc
    apply hf
    rw [← he, h]
    simp
  apply res_sq a (c / b) (div_ne_zero hc hb)
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hb)]
  exact he

/-- Here s=(y+z)/g and k=m/g. Only odd primes are used. -/
private theorem res_bad [Fact p.Prime] (y z g k s h d u v : ZMod p)
    (h2 : (2 : ZMod p) ≠ 0) (cyz : y ≠ 0 ∨ z ≠ 0) (cks : k ≠ 0 ∨ s ≠ 0)
    (hs : y + z = g * s) (hh : h = y*z)
    (hd : d + s^2 = 4*k^2*h) (hu : u = 4*k*h) (hv : v = 4*h*s^2)
    (hb : u = 0 ∨ v = 0) : Res p (-d) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero 2 h2
  by_cases hz : s = 0
  · have hk := cks.resolve_right (not_not.mpr hz)
    have hsum : y+z=0 := by rw [hs,hz,mul_zero]
    have hy : y ≠ 0 := by
      intro hy
      exact cyz.resolve_left (not_not.mpr hy) (by simpa [hy] using hsum)
    have eqz : z = -y := by linear_combination hsum
    apply res_sq _ (2*k*y) (mul_ne_zero (mul_ne_zero h2 hk) hy)
    rw [hh,eqz,hz] at hd
    linear_combination -hd
  · have hk : k = 0 ∨ h = 0 := by
      by_contra! hkh
      rcases hb with hm | hm
      · rw [hu] at hm
        exact mul_ne_zero (mul_ne_zero h4 hkh.1) hkh.2 hm
      · rw [hv] at hm
        exact mul_ne_zero (mul_ne_zero h4 hkh.2) (pow_ne_zero 2 hz) hm
    apply res_sq _ s hz
    rcases hk with h0|h0 <;> rw [h0] at hd <;> linear_combination -hd

private theorem pos_res [Fact p.Prime] (a b u v d e r i j : ZMod p)
    (cab : a ≠ 0 ∨ b ≠ 0) (bad : u = 0 ∨ v = 0 → Res p (-d))
    (hm : a*b=r*i^2)
    (he : (a + b*u^2)*(a+b*v)+r*j^2 = a*b*(e*d)^2)
    (h : r=0) : Res p (-d) := by
  rw [h,zero_mul] at hm
  rw [h,zero_mul,add_zero,hm,zero_mul] at he
  have hb : b ≠ 0 := by
    intro hb
    have ha := cab.resolve_right (not_not.mpr hb)
    simp [hb,ha] at he
  have ha := (mul_eq_zero.mp hm).resolve_right hb
  apply bad
  rw [ha,zero_add,zero_add] at he
  rcases mul_eq_zero.mp he with f|f
  · exact Or.inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp f).resolve_left hb))
  · exact Or.inr ((mul_eq_zero.mp f).resolve_left hb)

private theorem neg_res [Fact p.Prime] (a b u v d e r i j : ZMod p)
    (cab : a ≠ 0 ∨ b ≠ 0) (bad : u = 0 ∨ v = 0 → Res p (-d))
    (hm : a*b=r*i^2)
    (he : (a + b*u^2)*(a+b*v)+r*j^2 = a*b*(e*d)^2)
    (h : d=0) (huv : v=u^2) : Res p (-r) := by
  have hu : u ≠ 0 := by
    intro hz
    have hf := (bad (Or.inl hz)).1
    simp [h] at hf
  by_cases hz : a + b*u^2 = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact cab.resolve_right (not_not.mpr hb) (by simpa [hb] using hz)
    apply res_cancel _ i (b*u) (mul_ne_zero hb hu)
    linear_combination hm - b * hz
  · rw [h,huv] at he
    apply res_cancel _ j (a+b*u^2) hz
    linear_combination -he

/-- Purely integral version. The square factor c² does not need to be squarefree. -/
theorem integral_obstruction (y z g k s h u v a b d D c r i j : ℕ)
    (cyz : Nat.Coprime y z) (cks : Nat.Coprime k s) (cab : Nat.Coprime a b)
    (hs : y+z=g*s) (hh : h=y*z) (hD : D+s^2=4*k^2*h)
    (hu : u=4*k*h) (hv : v=4*h*s^2) (hdc : D=d*c^2)
    (hd : d%8=7) (hr : 0 < r) (hm : a*b=r*i^2)
    (he : (a+b*u^2)*(a+b*v)+r*j^2=a*b*(g*D)^2) : False := by
  have loc : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ((r : ZMod p) = 0 → Res p (-(d : ZMod p))) ∧
      ((d : ZMod p) = 0 → Res p (-(r : ZMod p))) := by
    intro p hp hpo
    let _inst : Fact p.Prime := ⟨hp⟩
    have hs' := congrArg (Nat.castRingHom (ZMod p)) hs
    have hh' := congrArg (Nat.castRingHom (ZMod p)) hh
    have hD' := congrArg (Nat.castRingHom (ZMod p)) hD
    have hu' := congrArg (Nat.castRingHom (ZMod p)) hu
    have hv' := congrArg (Nat.castRingHom (ZMod p)) hv
    have hm' := congrArg (Nat.castRingHom (ZMod p)) hm
    have he' := congrArg (Nat.castRingHom (ZMod p)) he
    have hdc' := congrArg (Nat.castRingHom (ZMod p)) hdc
    simp only [Nat.coe_castRingHom] at hs' hh' hD' hu' hv' hm' he' hdc'
    push_cast at hs' hh' hD' hu' hv' hm' he' hdc'
    have bad := res_bad y z g k s h D u v (two_ne_zero hp hpo)
      (coprime_mod cyz hp) (coprime_mod cks hp) hs' hh' hD' hu' hv'
    constructor
    · intro q
      obtain ⟨hn,t,ht⟩ := pos_res (p := p) a b u v D g r i j (coprime_mod cab hp) bad hm' he' q
      have ht0 : t ≠ 0 := by
        intro h0
        rw [ht,h0,zero_mul] at hn
        contradiction
      apply res_cancel (p := p) _ c t ht0
      rw [neg_mul,← hdc',ht,pow_two]
    · intro q
      have h0 : (D : ZMod p) = 0 := by rw [hdc',q,zero_mul]
      apply neg_res (p := p) a b u v D g r i j (coprime_mod cab hp) bad hm' he' h0
      rw [hu',hv']
      rw [h0] at hD'
      linear_combination 4*(h : ZMod p)*hD'
  apply jacobi_obstruction d r hd hr
  · intro p hp q hpr
    exact (loc p hp q).1 ((ZMod.natCast_eq_zero_iff r p).mpr hpr)
  · intro p hp q hpd
    exact (loc p hp q).2 ((ZMod.natCast_eq_zero_iff d p).mpr hpd)

end Reciprocal

/-! ## Arithmetic -/

namespace Reciprocal

private theorem odd_squares (x : ℤ) (hx : x % 2 = 1) :
    ∃ t : ℤ, x^2=1+8*t := by
  let u := x/4
  rcases (show x=4*u+1 ∨ x=4*u+3 by unfold u; omega) with h|h
  · refine ⟨2*u^2+u, ?_⟩
    rw [h]
    ring
  · refine ⟨2*u^2+3*u+1, ?_⟩
    rw [h]
    ring

/-- At the dyadic place only an integral congruence is needed. -/
theorem dyadic_part (D g m y z : ℕ) (hg : g%2=1) (hm : m%2=1)
    (hyz : y%4 ≠ z%4) (he : g^2*D+(y+z)^2=4*m^2*(y*z)) :
    ∃ d c : ℕ, D=d*c^2 ∧ d%8=7 := by
  obtain ⟨t, ht⟩ := odd_squares (m:ℤ) (by omega)
  obtain ⟨b, hb⟩ := odd_squares (g:ℤ) (by omega)
  have he' : (g:ℤ)^2*D+((y:ℤ)+z)^2=4*(m:ℤ)^2*(y*z) := by exact_mod_cast he
  rw [ht,hb] at he'
  have hh : (D:ℤ) + 8*b*D + ((y:ℤ)-z)^2 = 32*(t*y*z) := by
    linear_combination he'
  by_cases q : ((y:ℤ)-z)%2=1
  · obtain ⟨u, hu⟩ := odd_squares _ q
    rw [hu] at hh
    refine ⟨D,1,by simp,?_⟩
    rw [show 8*b*(D:ℤ)=8*(b*D) by ring] at hh
    omega
  · let v : ℤ := ((y:ℤ)-z)/2
    have hv : v%2=1 := by unfold v; omega
    have hv' : (y:ℤ)-z=2*v := by unfold v; omega
    obtain ⟨u, hu⟩ := odd_squares _ hv
    rw [hv',mul_pow,hu] at hh
    rw [show 8*b*(D:ℤ)=8*(b*D) by ring] at hh
    have hD : D = D/4*2^2 := by omega
    refine ⟨D/4,2,hD,?_⟩
    have hx : (D:ℤ)=4*((D/4:ℕ):ℤ) := by omega
    rw [hx, show b*(4*((D/4:ℕ):ℤ))=4*(b*((D/4:ℕ):ℤ)) by ring] at hh
    omega

/-- Positive rational numbers have reduced positive integral representatives. -/
theorem pos_repr (x : ℚ) (hx : 0<x) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a.Coprime b ∧ x = (a:ℚ)/b := by
  have h := Rat.num_nonneg.mpr hx.le
  have eq : x=(x.num.natAbs:ℚ)/x.den := by
    have hy : (x.num.natAbs:ℚ)=(x.num:ℚ) := by
      have hn : (x.num.natAbs:ℤ)=x.num := by rw [Int.natCast_natAbs,abs_of_nonneg h]
      rw [← Int.cast_natCast,hn]
    rw [hy,Rat.num_div_den]
  refine ⟨x.num.natAbs,x.den,?_,x.den_pos,x.reduced,eq⟩
  by_contra! h'
  have hz : x.num.natAbs = 0 := by omega
  rw [eq,hz] at hx
  simp at hx

/-- Clear the reduced square L². We do not need to extract a squarefree part. -/
theorem split_square (a b u v g D : ℕ) (L : ℚ) (ha : 0<a) (hb : 0<b)
    (he : ((a:ℚ)+b*(u:ℚ)^2)*(a+b*(v:ℚ))+a*b*L^2=a*b*((g:ℚ)*D)^2) :
    ∃ r i j : ℕ, 0<r ∧ a*b=r*i^2 ∧
      (a+b*u^2)*(a+b*v)+r*j^2=a*b*(g*D)^2 := by
  let i := L.den
  let j := L.num.natAbs
  have hi : 0 < i := L.den_pos
  have hiv : (i:ℚ) ≠ 0 := by positivity
  have hm : L * (i : ℚ) = (L.num : ℚ) := (div_eq_iff hiv).mp L.num_div_den |>.symm
  have hq : (j:ℚ)^2 = (L*(i:ℚ))^2 := by
    rw [hm]
    exact_mod_cast Int.natAbs_sq L.num
  have hq' : (((a:ℚ)+b*(u:ℚ)^2)*(a+b*(v:ℚ)))*(i:ℚ)^2+a*b*(j:ℚ)^2=
      a*b*((g:ℚ)*D)^2*(i:ℚ)^2 := by
    rw [hq]
    linear_combination (i:ℚ)^2 * he
  have hn : (a+b*u^2)*(a+b*v)*i^2+a*b*j^2=a*b*(g*D)^2*i^2 := by
    exact_mod_cast hq'
  have hdiv : i^2 ∣ a*b*j^2 := by
    apply (Nat.dvd_add_right (dvd_mul_left (i^2) ((a+b*u^2)*(a+b*v)))).mp
    rw [hn]
    exact dvd_mul_left _ _
  have hc : i.Coprime j := L.reduced.symm
  obtain ⟨r, hr⟩ := ((hc.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hdiv
  refine ⟨r,i,j,?_,hr.trans (Nat.mul_comm _ _),?_⟩
  · by_contra! hx
    have hz : r = 0 := by omega
    rw [hz,mul_zero] at hr
    exact (Nat.mul_pos ha hb).ne' hr
  · apply Nat.eq_of_mul_eq_mul_right (pow_pos hi 2)
    rw [hr] at hn ⊢
    convert hn using 1
    ring

end Reciprocal

/-! ## FourCurve -/

namespace Reciprocal

/-- Two-variable product relation after dividing y,z by their common divisor. -/
def PairEq (m w x y z : ℚ) : Prop :=
  (w+x+(y+z))*((w+x)*(y*z)+(y+z)*(w*x)) = 4*m^2*(y*z)*(w*x)

private theorem positive_D (w x g k s h : ℚ)
    (hw : 0 < w) (hx : 0 < x) (hg : 0 < g) (hs : 0 < s) (hh : 0 < h)
    (he : (w+x+g*s)*((w+x)*h+g*s*(w*x)) = 4*(g*k)^2*h*(w*x)) :
    s^2 < 4*k^2*h := by
  have he' : (w+x)*((w+x)*h+g*s*(w*x)+g*s*h) =
      (4*k^2*h-s^2)*(g^2*(w*x)) := by
    linear_combination he
  have h1 : 0 < (4*k^2*h-s^2)*(g^2*(w*x)) := by rw [← he']; positivity
  exact sub_pos.mp (pos_of_mul_pos_left h1 (by positivity))

private theorem rational_curve (w x g k s h D : ℚ)
    (hw : 0 < w) (hx : 0 < x) (hg : 0 < g) (hs : 0 < s) (hh : 0 < h)
    (hd : D+s^2=4*k^2*h)
    (he : (w+x+g*s)*((w+x)*h+g*s*(w*x)) = 4*(g*k)^2*h*(w*x)) :
    ∃ T L : ℚ, 0<T ∧
     (T+(4*k*h)^2)*(T+4*h*s^2)+T*L^2=T*(g*D)^2 := by
  let R := w+x
  let P := w*x
  let Z := R*h+g*s*P
  let T := 4*s*Z/g
  have hR : 0<R := by unfold R; positivity
  have hP : 0<P := by unfold P; positivity
  have hZ : 0<Z := by unfold Z; positivity
  have E : (R+g*s)*Z=4*(g*k)^2*h*P := he
  have G : R*(Z+g*s*h)=g^2*D*P := by
    unfold Z at E ⊢
    linear_combination E - g^2*P*hd
  have hU : R*(T+(4*k*h)^2)=4*Z*D := by
    apply mul_left_cancel₀ (show g^2*P ≠ 0 by positivity)
    have hT : g*T=4*s*Z := by unfold T; field_simp
    have hZE : Z=R*h+g*s*P := rfl
    linear_combination 4*Z*G - 4*R*h*E + g*R*P*hT - 4*R*Z*hZE
  have hV : R*(T+4*h*s^2)=4*g*s*D*P := by
    apply mul_left_cancel₀ hg.ne'
    have hT : g*T=4*s*Z := by unfold T; field_simp
    linear_combination 4*s*G+R*hT
  have hprod : R^2*((T+(4*k*h)^2)*(T+4*h*s^2))=4*P*T*(g*D)^2 := by
    rw [sq R,mul_mul_mul_comm R R,hU,hV]
    unfold T
    field_simp
  have hsquare : 4*P+(x-w)^2=R^2 := by unfold P R; ring
  refine ⟨T,(x-w)*g*D/R, by unfold T; positivity, ?_⟩
  apply mul_left_cancel₀ (show R^2 ≠ 0 by positivity)
  rw [mul_add,hprod,div_pow,← mul_assoc (R^2) T,mul_comm (R^2) T,
      mul_assoc T (R^2),mul_div_cancel₀ _ (show R^2 ≠ 0 by positivity)]
  linear_combination T*(g*D)^2*hsquare

/-- Admissible coordinates for both kinds of m. -/
def GoodPair (m y z : ℕ) : Prop :=
  (m%2=1 ∧ y%4 ≠ z%4) ∨ (m%4=0 ∧ (y+z)%4 ≠ 0)

private theorem dyadic_both (D m g k s y z : ℕ)
    (hc : k.Coprime s) (hm : g*k=m) (hs : y+z=g*s)
    (hd : D+s^2=4*k^2*(y*z)) (hp : GoodPair m y z) :
    ∃ d c : ℕ, D=d*c^2 ∧ d%8=7 := by
  rcases hp with ⟨ho,hyz⟩|⟨ho,hyz⟩
  · have hg : g%2=1 := by
      rw [← hm,Nat.mul_mod] at ho
      by_contra! h
      rw [show g%2=0 by omega] at ho
      simp at ho
    apply dyadic_part D g m y z hg ho hyz
    rw [hs,← hm]
    calc
      _ = g^2 * (D+s^2) := by ring
      _ = _ := by rw [hd]; ring
  · have hg : g%4 ≠ 0 := by
      intro hf
      apply hyz
      rw [hs,Nat.mul_mod,hf]
      simp
    have hk : k%2=0 := by
      rw [← hm,Nat.mul_mod] at ho
      by_contra! h
      rcases show k%4=1 ∨ k%4=3 by omega with q|q <;> rw [q] at ho <;> omega
    have hs2 : s%2=1 := by
      by_contra! h
      have he := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hk)
        (Nat.dvd_of_mod_eq_zero (show s%2=0 by omega))
      rw [hc.gcd_eq_one] at he
      omega
    have hs8 : s^2%8=1 := by
      rw [Nat.pow_mod]
      rcases show s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 by omega with q|q|q|q <;>
        rw [q]
    have he : D+s^2=16*((k/2)^2*(y*z)) := by
      calc
        _ = 4*(2*(k/2))^2*(y*z) := by
          rw [show 2*(k/2)=k by omega,hd]
        _ = _ := by ring
    exact ⟨D,1,by simp,by omega⟩

/-- The normalized pair obstruction for arbitrary positive rational w,x. -/
theorem normalized_four (m y z : ℕ) (w x : ℚ)
    (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hx : 0 < x)
    (cyz : y.Coprime z) (hp : GoodPair m y z)
    (he : PairEq m w x y z) : False := by
  let g := m.gcd (y+z)
  let k := m/g
  let s := (y+z)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
  have hgm : g*k=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (y+z))
  have hgs : y+z=g*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m (y+z))).symm
  have hks : k.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hs : 0 < s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hgs
    omega
  have h1 : (y:ℚ)+z=(g:ℚ)*s := by exact_mod_cast hgs
  have h2 : (g:ℚ)*k=m := by exact_mod_cast hgm
  unfold PairEq at he
  rw [h1,← h2] at he
  have hlt := positive_D w x g k s ((y:ℚ)*z) hw hx (by positivity)
    (by positivity) (by positivity) he
  have hlt' : s^2 < 4*k^2*(y*z) := by exact_mod_cast hlt
  let D := 4*k^2*(y*z)-s^2
  have hd : D+s^2=4*k^2*(y*z) := Nat.sub_add_cancel hlt'.le
  obtain ⟨d,c,hdc,hd8⟩ := dyadic_both D m g k s y z hks hgm hgs hd hp
  obtain ⟨T,L,hT,hl⟩ := rational_curve w x g k s ((y:ℚ)*z) D hw hx
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hd) he
  obtain ⟨a,b,ha,hb,cab,ht⟩ := pos_repr T hT
  have ha' := (eq_div_iff (by positivity : (b:ℚ) ≠ 0)).mp ht
  let u := 4*k*(y*z)
  let v := 4*(y*z)*s^2
  have hk : ((a:ℚ)+b*(u:ℚ)^2)*(a+b*(v:ℚ))+a*b*L^2=a*b*((g:ℚ)*D)^2 := by
    unfold u v
    push_cast
    rw [← ha']
    linear_combination (b:ℚ)^2 * hl
  obtain ⟨r,i,j,hr,hm,hj⟩ := split_square a b u v g D L ha hb hk
  exact integral_obstruction y z g k s (y*z) u v a b d D c r i j
    cyz hks cab hgs rfl hd rfl rfl hdc hd8 hr hm hj

end Reciprocal

/-! ## FourBound -/

namespace Reciprocal

private theorem scale_pair (m w x y z t : ℚ) (ht : t ≠ 0)
    (he : PairEq m w x y z) : PairEq m (w/t) (x/t) (y/t) (z/t) := by
  unfold PairEq at he ⊢
  field_simp
  linear_combination he

private theorem no_good (m w x y z : ℕ) (hw : 0 < w) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (he : PairEq m w x y z) : ¬GoodPair m y z := by
  intro hp
  let t := y.gcd z
  let Y := y/t
  let Z := z/t
  have ht : 0<t := Nat.gcd_pos_of_pos_right y hz
  have hty : t*Y=y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)
  have htz : t*Z=z := Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)
  have hY : 0<Y := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hty
    exact hy.ne' hty.symm)
  have hZ : 0<Z := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at htz
    exact hz.ne' htz.symm)
  have hc : Y.Coprime Z := Nat.coprime_div_gcd_div_gcd ht
  have hgood : GoodPair m Y Z := by
    rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
    · refine Or.inl ⟨h1,fun q => h2 ?_⟩
      rw [←hty,←htz,Nat.mul_mod,Nat.mul_mod t Z,q]
    · refine Or.inr ⟨h1,fun q => h2 ?_⟩
      rw [←hty,←htz,←Nat.left_distrib,Nat.mul_mod,q,mul_zero]
      decide
  have htt : (t:ℚ) ≠ 0 := by positivity
  have y' : (y:ℚ)/t=Y := by
    apply (div_eq_iff htt).mpr
    exact_mod_cast hty.symm.trans (Nat.mul_comm t Y)
  have z' : (z:ℚ)/t=Z := by
    apply (div_eq_iff htt).mpr
    exact_mod_cast htz.symm.trans (Nat.mul_comm t Z)
  have htr := scale_pair _ _ _ _ _ _ htt he
  rw [y',z'] at htr
  exact normalized_four m Y Z _ _ hY hZ (by positivity) (by positivity) hc hgood htr

private theorem all_even (m w x y z : ℕ) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hm : m%2=1 ∨ m%4=0) (he : PairEq m w x y z) :
    w%2=0 ∧ x%2=0 ∧ y%2=0 ∧ z%2=0 := by
  have h1 := no_good m w x y z hw hx hy hz he
  have h2 := no_good m y x w z hy hx hw hz (by
    unfold PairEq at he ⊢
    linear_combination he)
  have h3 := no_good m w y x z hw hy hx hz (by
    unfold PairEq at he ⊢
    linear_combination he)
  have h4 := no_good m w z x y hw hz hx hy (by
    unfold PairEq at he ⊢
    linear_combination he)
  unfold GoodPair at h1 h2 h3 h4
  rcases hm with hmo|hm4
  · have cw : w ≡ z [MOD 4] := by unfold Nat.ModEq; omega
    have cx : x ≡ z [MOD 4] := by unfold Nat.ModEq; omega
    have cy : y ≡ z [MOD 4] := by unfold Nat.ModEq; omega
    have hs : 4 ∣ w+x+(y+z) := by omega
    have hq : 4 ∣ (w+x)*(y*z)+(y+z)*(w*x) := by
      have cz : z ≡ z [MOD 4] := Nat.ModEq.refl z
      have cc := ((cw.add cx).mul (cy.mul cz)).add ((cy.add cz).mul (cw.mul cx))
      apply Nat.dvd_of_mod_eq_zero
      calc
        _ = ((z+z)*(z*z)+(z+z)*(z*z))%4 := cc
        _ = 0 := by
          rw [show (z+z)*(z*z)+(z+z)*(z*z)=4*(z*z*z) by ring]
          exact Nat.mul_mod_right 4 _
    have he' : (w+x+(y+z))*((w+x)*(y*z)+(y+z)*(w*x))=4*(m^2*(y*z)*(w*x)) := by
      unfold PairEq at he
      rw [← Nat.mul_assoc 4 _ _,← Nat.mul_assoc 4 _ _]
      exact_mod_cast he
    have hf := Nat.mul_dvd_mul hs hq
    rw [he'] at hf
    have hr := Nat.dvd_of_mul_dvd_mul_left (show 0 < 4 by decide) hf
    by_cases hz2 : z%2=0
    · omega
    have how : Odd w := Nat.odd_iff.mpr (by omega)
    have hox : Odd x := Nat.odd_iff.mpr (by omega)
    have hoy : Odd y := Nat.odd_iff.mpr (by omega)
    have hoz : Odd z := Nat.odd_iff.mpr (by omega)
    have hp := Nat.odd_iff.mp ((((Nat.odd_iff.mpr hmo).pow : Odd (m^2)).mul (hoy.mul hoz)).mul (how.mul hox))
    omega
  · omega

private theorem half_cast (n : ℕ) (h : n%2=0) :
    ((n/2:ℕ) : ℚ) = (n:ℚ)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
  exact_mod_cast (show n/2*2=n by omega)

/-- A uniform four-variable obstruction by descent and quadratic reciprocity. -/
theorem four_pair_impossible (m : ℕ) (hm : m % 4 ≠ 2)
    (w x y z : ℕ) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    ¬ PairEq m w x y z := by
  induction w using Nat.strong_induction_on generalizing x y z with
  | ind w ih =>
    intro he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := all_even m w x y z hw hx hy hz (by omega) he
    apply ih (w/2) (by omega) (x/2) (y/2) (z/2) (by omega) (by omega) (by omega) (by omega)
    rw [half_cast w h₁,half_cast x h₂,half_cast y h₃,half_cast z h₄]
    exact scale_pair _ _ _ _ _ 2 (by norm_num) he

/-- No positive integral point on the four-term product level 4 m²
when the natural number m is not 2 modulo 4. -/
theorem four_product_impossible (m : ℕ) (hm : m % 4 ≠ 2)
    (w x y z : ℕ) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    ((w:ℚ)+x+y+z)*(1/(w:ℚ)+1/(x:ℚ)+1/(y:ℚ)+1/(z:ℚ)) ≠ 4*(m:ℚ)^2 := by
  intro he
  apply four_pair_impossible m hm w x y z hw hx hy hz
  unfold PairEq
  field_simp at he
  linear_combination he

/-- Lower bound witness in the original variables. -/
theorem four_eight_impossible (a b c d : ℕ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) :
    (a:ℚ)/(b+c+(d:ℚ))+(b:ℚ)/(a+c+(d:ℚ))+
      (c:ℚ)/(a+b+(d:ℚ))+(d:ℚ)/(a+b+(c:ℚ)) ≠ 8 := by
  intro he
  apply four_pair_impossible 3 (by decide) (b+c+d) (a+c+d) (a+b+d) (a+b+c)
    (by omega) (by omega) (by omega) (by omega)
  unfold PairEq
  push_cast
  field_simp at he
  linear_combination 3*he

#print axioms four_product_impossible
#print axioms four_eight_impossible
end Reciprocal

/-! ## Threshold -/

namespace Reciprocal

/-- The original expression with rational division. -/
def value {n : ℕ} (x : Fin n → ℕ) : ℚ :=
  ∑ i, (x i : ℚ) / ((∑ j, (x j : ℚ)) - (x i : ℚ))

def Solves (n N : ℕ) : Prop :=
  ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ value x = (N : ℚ)

def Universal (g : ℕ) : Prop :=
  ∀ n : ℕ, g ≤ n → ∀ N : ℕ, 2 ≤ N → Solves n N

/-- The entire obstruction family in the variables of the question. -/
theorem original_four_family (s : ℕ) (hs : s % 4 ≠ 2)
    (x : Fin 4 → ℕ) (hx : ∀ i, 0 < x i) :
    value x ≠ 12*(s:ℚ)^2-4 := by
  have hm : (3*s)%4 ≠ 2 := by omega
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  intro he
  apply four_pair_impossible (3*s) hm
    (x 1+x 2+x 3) (x 0+x 2+x 3) (x 0+x 1+x 3) (x 0+x 1+x 2)
    (by omega) (by omega) (by omega) (by omega)
  unfold PairEq
  push_cast
  unfold value at he
  simp only [Fin.sum_univ_four] at he
  have h4 :
      (x 0:ℚ)/((x 1:ℚ)+x 2+x 3)+(x 1:ℚ)/((x 0:ℚ)+x 2+x 3)+
      (x 2:ℚ)/((x 0:ℚ)+x 1+x 3)+(x 3:ℚ)/((x 0:ℚ)+x 1+x 2)=12*(s:ℚ)^2-4 := by
    convert he using 1
    ring
  field_simp at h4
  linear_combination 3*h4

theorem not_solves_four_eight : ¬ Solves 4 8 := by
  rintro ⟨x,hx,he⟩
  apply original_four_family 1 (by decide) x hx
  rw [he]
  norm_num

/-- Every possible uniform threshold is at least five. -/
theorem threshold_lower {g : ℕ} (h : Universal g) : 5 ≤ g := by
  by_contra! hh
  exact not_solves_four_eight (h 4 (by omega) 8 (by decide))

#print axioms original_four_family
#print axioms not_solves_four_eight
#print axioms threshold_lower
end Reciprocal

/- Rational lifting for the reciprocal-sum problem. -/
set_option autoImplicit false
namespace Reciprocal

def Normal (N : ℕ) (l : List ℚ) : Prop :=
  (∀ a ∈ l, 0 < a ∧ a < 1) ∧ l.sum+1=(l.length:ℚ) ∧
  (l.map (fun a => 1/a)).sum=(l.length:ℚ)+N

/-- Clear all denominators at once. -/
private theorem clear_all {n : ℕ} (r : Fin n → ℚ) (hr : ∀ i, 0 < r i) :
    ∃ (D : ℕ) (x : Fin n → ℕ), 0 < D ∧ (∀ i, 0 < x i) ∧
      ∀ i, (x i : ℚ) = D * r i := by
  choose u v hu hv _hc ht using fun i => pos_repr (r i) (hr i)
  let D : ℕ := ∏ i, v i
  have hD : 0 < D := Finset.prod_pos (fun i _ => hv i)
  have hd : ∀ i, v i ∣ D := fun i => Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  choose t hdt using hd
  refine ⟨D, fun i => u i*t i, hD, ?_, ?_⟩
  · intro i
    have ht' : 0 < t i := Nat.pos_of_ne_zero (by
      intro hz
      have hh := hdt i
      rw [hz,mul_zero] at hh
      exact hD.ne' hh)
    exact Nat.mul_pos (hu i) ht'
  · intro i
    simp only [ht i, hdt i, Nat.cast_mul]
    have hvi : (v i : ℚ) ≠ 0 := by exact_mod_cast (hv i).ne'
    field_simp

/-- A rational strict point gives a positive integral solution. -/
theorem solves_of_normal (N : ℕ) (l : List ℚ) (h : Normal N l) :
    Solves l.length N := by
  obtain ⟨hpos,hs,hi⟩ := h
  let a : Fin l.length → ℚ := l.get
  have ha : ∀ i, 0 < a i ∧ a i < 1 := fun i => hpos _ (l.get_mem i)
  have hs' : (∑ i, a i) + 1 = (l.length:ℚ) := by
    rw [← Fin.sum_ofFn,show List.ofFn a=l from List.ofFn_get l]
    exact hs
  have hi' : (∑ i, 1/a i)=(l.length:ℚ)+N := by
    have hf := congrArg (fun v : List ℚ => (v.map (fun q => 1/q)).sum)
      (show List.ofFn a=l from List.ofFn_get l)
    simp only [List.map_ofFn, Fin.sum_ofFn, Function.comp_def] at hf
    exact hf.trans hi
  obtain ⟨D,x,hD,hx,eq⟩ := clear_all (fun i => 1-a i)
    (fun i => sub_pos.mpr (ha i).2)
  have hsum : (∑ i, (x i:ℚ))=(D:ℚ) := by
    simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [←hs']
    ring
  refine ⟨x,hx,?_⟩
  unfold value
  rw [hsum]
  calc
    _ = ∑ i, (1/a i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i]
      have hq := (ha i).1
      rw [show (D:ℚ)-D*(1-a i) = D*a i by ring]
      field_simp
    _ = _ := by
      rw [Finset.sum_sub_distrib,hi',Finset.sum_const]
      simp


/-- The room reserved for a fixed number of successive reflections. -/
def Room (p q A : ℚ) (m : ℕ) : Prop :=
  0 < A ∧ 1/2 ≤ p ∧ 1/2 ≤ q ∧ p ≤ 1-A ∧ q ≤ 1-A ∧
  |p-q| * (4*36^m) ≤ A

def scale (p q : ℚ) : ℚ := (1+p+q)/(p+q+p*q)

private theorem head_bound (p q A : ℚ)
    (ha : 0<A) (hp : 1/2 ≤ p) (hq : 1/2 ≤ q)
    (hu : p ≤ 1-A) (hv : q ≤ 1-A) (hd : q-p ≤ A/4) :
    q * scale p q ≤ 1-A/12 := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hden : 0 < p+q+p*q := by positivity
  have hupper : p+q+p*q ≤ 3 := by
    have hprod : p*q ≤ 1*1 :=
      mul_le_mul (by linarith) (by linarith) hq'.le (by norm_num)
    linarith
  have hgap : A/2 ≤ q*(1-q) := by
    have hh := mul_le_mul hq (show A ≤ 1-q by linarith) ha.le hq'.le
    linarith
  unfold scale
  rw [←mul_div_assoc,div_le_iff₀ hden]
  linarith [mul_le_mul_of_nonneg_left hupper ha.le]

private theorem room_step (p q A : ℚ) (m : ℕ) (h : Room p q A (m+1)) :
    Room (q*scale p q) (p*scale p q) (A/12) m ∧
    0 < p*q*scale p q ∧ p*q*scale p q < 1 := by
  obtain ⟨ha,hp,hq,hu,hv,hd⟩ := h
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hden : 0 < p+q+p*q := by positivity
  have hmul : p*q ≤ 1*1 :=
    mul_le_mul (by linarith) (by linarith) hq'.le (by norm_num)
  have hl : 1 ≤ scale p q := by
    unfold scale
    rw [le_div_iff₀ hden]
    linarith
  have hr : scale p q ≤ 3 := by
    unfold scale
    rw [div_le_iff₀ hden]
    linarith [mul_pos hp' hq']
  have hn : 0 < scale p q := by linarith
  have hsmall : |p-q| ≤ A/4 := by
    have hh := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show (1:ℚ) ≤ 36 by norm_num) (n := m+1)) (abs_nonneg (p-q))
    linarith
  have he₁ := head_bound p q A ha hp hq hu hv (by linarith [(abs_le.mp hsmall).1])
  have he₂ := head_bound q p A ha hq hp hv hu (abs_le.mp hsmall).2
  have hswap : scale q p = scale p q := by unfold scale; congr 1 <;> ring
  rw [hswap] at he₂
  refine ⟨⟨by positivity, ?_, ?_, he₁, he₂, ?_⟩, by positivity, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl hq'.le]
  · linarith [mul_le_mul_of_nonneg_left hl hp'.le]
  · rw [←sub_mul,abs_mul,abs_of_pos hn,abs_sub_comm q p]
    rw [pow_succ] at hd
    have hh := mul_le_mul_of_nonneg_left hr
      (show (0:ℚ) ≤ |p-q| * 36^m by positivity)
    linarith
  · rw [mul_assoc]
    have hm := mul_lt_mul_of_pos_left (show q*scale p q < 1 by linarith) hp'
    linarith


private theorem same_sums (p q : ℚ) (hp : 0 < p) (hq : 0 < q) :
    let r := scale p q
    q*r+p*r+p*q*r=p+q+1 ∧ 1/(q*r)+1/(p*r)+1/(p*q*r)=1/p+1/q+1 := by
  dsimp only [scale]
  constructor <;> field_simp <;> ring

theorem solves_lift (N m : ℕ) (p q A : ℚ) (l : List ℚ)
    (h : Normal N (p::q::l)) (hr : Room p q A m) :
    Solves ((p::q::l).length + m) N := by
  induction m generalizing p q A l with
  | zero => exact solves_of_normal _ _ h
  | succ m ih =>
    obtain ⟨hstep,hz₁,hz₂⟩ := room_step p q A m hr
    have hp := (h.1 p (by simp)).1
    have hq := (h.1 q (by simp)).1
    obtain ⟨hs,hi⟩ := same_sums p q hp hq
    let r := scale p q
    have hnew : Normal N (q*r::p*r::p*q*r::l) := by
      refine ⟨?_,?_,?_⟩
      · obtain ⟨ha,h₁,h₂,h₃,h₄,_⟩ := hstep
        intro a hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with hmem | hmem | hmem | hmem
        · subst a
          unfold r
          constructor <;> linarith
        · subst a
          unfold r
          constructor <;> linarith
        · subst a
          exact ⟨hz₁,hz₂⟩
        · exact h.1 a (by simp [hmem])
      · have hs' := h.2.1
        unfold r
        simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hs' ⊢
        linarith
      · have hi' := h.2.2
        unfold r
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hi' ⊢
        linarith
    have out := ih _ _ _ _ hnew hstep
    convert out using 1
    simp only [List.length_cons]
    omega


/-- The entire n ≥ 5, N=2 line is independent of the prime-value input. -/
theorem solves_two (n : ℕ) (hn : 5 ≤ n) : Solves n 2 := by
  let l : List ℚ := [96/245,224/245,240/245]
  have h : Normal 2 ((6/7)::(6/7)::l) := by
    norm_num [Normal,l,List.sum_cons]
  have hr : Room (6/7) (6/7) (1/7) (n-5) := by norm_num [Room]
  have out := solves_lift _ _ _ _ _ _ h hr
  convert out using 1
  simp only [l,List.length_cons,List.length_nil]
  omega

#print axioms solves_of_normal
#print axioms solves_lift
#print axioms solves_two
end Reciprocal

/- The purely rational interface for the prime-value and Selmer argument.
   No axiom asserting the existence of a point is introduced. -/
set_option autoImplicit false
namespace Reciprocal

def NegativePoint (K ε : ℚ) : Prop :=
  ∃ t μ a b : ℚ, 14 < t ∧ t < K ∧ 0 < μ ∧ μ < ε ∧
    (1-μ)*(t-1)*(K-t)=16*t ∧ a < 0 ∧
    b^2=a*(a^2+2*(1+μ)*a+(1-μ)^2)

def PointInput : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ ε : ℚ, 0 < ε → NegativePoint (4*((N:ℚ)+5)) ε

/-- A negative horizontal coordinate yields both sides of the rectangle. -/
theorem negative_to_rectangle (μ a b : ℚ) (hm : μ < 1) (ha : a < 0)
    (he : b^2=a*(a^2+2*(1+μ)*a+(1-μ)^2)) :
    ∃ w z : ℚ, w^2 ≤ μ ∧ z^2 ≤ μ ∧ (1-w^2)*(1-z^2)=1-μ := by
  let w := b/(2*a)
  let z := (a+(1-μ))/(a-(1-μ))
  have ha' := ha.ne
  have hden : a-(1-μ) ≠ 0 := by linarith
  have hw : 1-w^2 = -(a-(1-μ))^2/(4*a) := by
    unfold w
    field_simp
    linear_combination -4*he
  have hz : 1-z^2 = -4*a*(1-μ)/(a-(1-μ))^2 := by
    unfold z
    field_simp
    ring
  have hwp : 0 < 1-w^2 := by
    rw [hw]
    exact div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hden]) (by linarith)
  have hzp : 0 < 1-z^2 := by
    rw [hz]
    exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero hden)
  have hprod : (1-w^2)*(1-z^2)=1-μ := by
    rw [hw,hz]
    field_simp
  refine ⟨w,z,?_,?_,hprod⟩
  · linarith [mul_nonneg (sq_nonneg z) hwp.le]
  · linarith [mul_nonneg (sq_nonneg w) hzp.le]

private def corner (t w z : ℚ) := (1-1/t)*(1+w)*(1+z)

private theorem corner_bounds (t A e u v : ℚ)
    (ht : 14 < t) (he : 0 < e) (he8 : e ≤ 1/8)
    (hA : A+3*e ≤ 1/t) (hu : |u| ≤ e) (hv : |v| ≤ e) :
    1/2 ≤ corner t u v ∧ corner t u v ≤ 1-A := by
  have h0 : 0<t := by linarith
  have hlow : 3/4 ≤ 1-1/t := by
    have hh : 1/t ≤ 1/4 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  have hhigh : 1-1/t ≤ 1 := by linarith [show 0 < 1/t by positivity]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  unfold corner
  constructor
  · calc
      _ ≤ (3/4:ℚ)*(7/8)*(7/8) := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul hlow (by linarith) (by norm_num) (by linarith))
        (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  · have hh := mul_le_mul (show 1+u ≤ 1+e by linarith)
      (show 1+v ≤ 1+e by linarith) (by linarith) (by linarith)
    rw [mul_assoc]
    calc
      _ ≤ (1-1/t)*(1+3*e) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hhigh he.le]


private theorem rectangle_sum (K t w z : ℚ) (ht : 14 < t) (hw : w^2 < 1)
    (hz : z^2 < 1) (he : (1-w^2)*(1-z^2)*(t-1)*(K-t)=16*t) :
    1/corner t w z+1/corner t w (-z)+1/corner t (-w) z+1/corner t (-w) (-z)+1/(4/t)=K/4 := by
  have ht' : 0 < t := by linarith
  have hr : 0 < 1-1/t := by
    have hx : 1/t < 1 := (div_lt_iff₀ ht').mpr (by linarith)
    linarith
  have hp : 0 < 1+w := by nlinarith [sq_nonneg (w+1)]
  have hm : 0 < 1+ -w := by nlinarith [sq_nonneg (w-1)]
  have hq : 0 < 1+z := by nlinarith [sq_nonneg (z+1)]
  have hn : 0 < 1+ -z := by nlinarith [sq_nonneg (z-1)]
  have hsum : 1/corner t w z+1/corner t w (-z)+1/corner t (-w) z+1/corner t (-w) (-z)
      = 4/((1-1/t)*((1+w)*(1+ -w))*((1+z)*(1+ -z))) := by
    generalize hh : 1-1/t=r at hr
    unfold corner
    rw [hh]
    field_simp
    ring
  rw [hsum, show (1+w)*(1+ -w)=1-w^2 by ring,show (1+z)*(1+ -z)=1-z^2 by ring]
  have hw' : 0 < 1-w^2 := sub_pos.mpr hw
  have hz' : 0 < 1-z^2 := sub_pos.mpr hz
  have ht1 : 0 < t-1 := by linarith
  rw [show (1-1/t)=(t-1)/t by field_simp]
  field_simp
  linear_combination -he

private theorem near_pair (t A e w z : ℚ) (m : ℕ)
    (ht : 14 < t) (ha : 0<A) (he : 0<e) (he8 : e ≤ 1/8)
    (hA : A+3*e ≤ 1/t) (heA : 16*e*36^m ≤ A)
    (hw : |w| ≤ e) (hz : |z| ≤ e) :
    Room (corner t w z) (corner t w (-z)) A m := by
  have h₁ := corner_bounds t A e w z ht he he8 hA hw hz
  have h₂ := corner_bounds t A e w (-z) ht he he8 hA hw (by rwa [abs_neg])
  refine ⟨ha,h₁.1,h₂.1,h₁.2,h₂.2,?_⟩
  have ht0 : 0<t := by linarith
  have hcoef : |(1-1/t)*(1+w)| ≤ 2 := by
    have low : 0 < 1-1/t := sub_pos.mpr ((div_lt_iff₀ ht0).mpr (by linarith))
    have pos := (abs_le.mp hw).1
    have up := (abs_le.mp hw).2
    have hw0 : 0 < 1+w := by linarith
    rw [abs_of_pos (mul_pos low hw0)]
    have hv : 1-1/t ≤ 1 := by linarith [show 0<1/t by positivity]
    linarith [mul_le_mul_of_nonneg_right hv hw0.le]
  rw [show corner t w z - corner t w (-z) = (1-1/t)*(1+w)*(2*z) by unfold corner; ring,
    abs_mul,abs_mul (2:ℚ),abs_of_pos (by norm_num : (0:ℚ)<2)]
  have hh := mul_le_mul hcoef (show 2*|z| ≤ 2*e by linarith) (by positivity) (by norm_num)
  have hx := mul_le_mul_of_nonneg_right hh (show (0:ℚ) ≤ 4*36^m by positivity)
  linarith


private theorem rectangle_normal (N : ℕ) (t A e w z : ℚ)
    (ht : 14<t) (ha : 0<A) (he : 0<e) (he8 : e≤1/8) (hA : A+3*e ≤ 1/t)
    (hw : |w| ≤ e) (hz : |z| ≤ e)
    (hid : (1-w^2)*(1-z^2)*(t-1)*(4*((N:ℚ)+5)-t)=16*t) :
    Normal N [corner t w z,corner t w (-z),corner t (-w) z,corner t (-w) (-z),4/t] := by
  have ht' : 0<t := by linarith
  have hc : ∀ u v : ℚ, |u| ≤ e → |v| ≤ e → 0 < corner t u v ∧ corner t u v < 1 := by
    intro u v hu hv
    obtain ⟨hlo,hup⟩ := corner_bounds t A e u v ht he he8 hA hu hv
    constructor <;> linarith
  have hw' : w^2 < 1 := by nlinarith [sq_abs w, abs_nonneg w]
  have hz' : z^2 < 1 := by nlinarith [sq_abs z, abs_nonneg z]
  refine ⟨?_,?_,?_⟩
  · intro a hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl
    · exact hc w z hw hz
    · exact hc w _ hw (by rwa [abs_neg])
    · exact hc _ z (by rwa [abs_neg]) hz
    · exact hc _ _ (by rwa [abs_neg]) (by rwa [abs_neg])
    · exact ⟨by positivity, (div_lt_iff₀ ht').mpr (by linarith)⟩
  · norm_num [List.sum_cons,corner]
    field_simp
    ring
  · have hh := rectangle_sum (4*((N:ℚ)+5)) t w z ht hw' hz' hid
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
               List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    linarith


/-- Everything after the analytic and arithmetic input, for every pair (n,N). -/
theorem threshold_upper_of_points (src : PointInput) : Universal 5 := by
  intro n hn N hN
  by_cases h : N = 2
  · subst N
    exact solves_two n hn
  have h3 : 3 ≤ N := by omega
  let K : ℚ := 4*((N:ℚ)+5)
  let m := n-5
  let A := 1/(2*K)
  let e := A/(16*36^m)
  have hK : 32 ≤ K := by
    unfold K
    have hn' : (3:ℚ) ≤ N := by exact_mod_cast h3
    linarith
  have hK0 : 0 < K := by linarith
  have ha : 0 < A := by unfold A; positivity
  have he : 0 < e := by unfold e; positivity
  have hpow : (1:ℚ) ≤ 36^m := one_le_pow₀ (by norm_num)
  have hA1 : A ≤ 1/16 := by unfold A; rw [div_le_iff₀ (by positivity)]; linarith
  have heA : 16*e*36^m = A := by unfold e; field_simp
  have hele : 16*e ≤ A := by linarith [mul_le_mul_of_nonneg_left hpow he.le]
  have he8 : e ≤ 1/8 := by linarith
  obtain ⟨t,μ,a,b,ht,htK,hm,hme,hF,hneg,hell⟩ := src N h3 (e^2) (by positivity)
  change t < K at htK
  have hμ : μ < 1 := by nlinarith
  obtain ⟨w,z,hw,hz,hr⟩ := negative_to_rectangle μ a b hμ hneg hell
  have hw' : |w| ≤ e := by nlinarith [sq_abs w]
  have hz' : |z| ≤ e := by nlinarith [sq_abs z]
  have hA : A+3*e ≤ 1/t := by
    have hh : 1/K ≤ 1/t :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) htK.le
    have h2 : 2*A=1/K := by unfold A; field_simp
    linarith
  rw [←hr] at hF
  have hs := rectangle_normal N t A e w z ht ha he he8 hA hw' hz' hF
  have hroom := near_pair t A e w z m ht ha he he8 hA heA.le hw' hz'
  have out := solves_lift N m _ _ _ _ hs hroom
  convert out using 1
  change n=5+(n-5)
  omega

/-- Conditional theorem. PointInput is an explicit hypothesis, not an axiom. -/
theorem threshold_five_of_points (src : PointInput) :
    IsLeast {g : ℕ | Universal g} 5 :=
  ⟨threshold_upper_of_points src, fun _ h => threshold_lower h⟩

#print axioms negative_to_rectangle
#print axioms threshold_upper_of_points
#print axioms threshold_five_of_points
end Reciprocal


#check Reciprocal.threshold_lower
#check Reciprocal.solves_two
#print Reciprocal.PointInput
#print Reciprocal.NegativePoint
#check Reciprocal.threshold_five_of_points
