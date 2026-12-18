import DotsCMDrift

/-! CP366–367. For any *fixed* integer polynomial primitive at two, every
sufficiently high CM head sees its Gauss norm to any prescribed accuracy.
There is no unit-value assumption after reduction, and the polynomial is
allowed repeated roots and arbitrary degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Drift

open Tate Return Filter Polynomial IsUltrametricDist
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
local notation "K₂" => ℂ_[2]

/-- In the finite ring F₂[T]/P, Frobenius is eventually periodic.
No reducedness or irreducibility is required. -/
theorem cycle {P:ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    ∃ a r:ℕ, 0<r ∧ ∃ Q R:ℤ[X],
      X^(2^a) - X^(2^(a+r)) = P*Q + C 2 * R := by
  let φ := Int.castRingHom (ZMod 2)
  let F := P.map φ
  have hf : F≠0 := hP
  have : Finite (AdjoinRoot F) := Finite.of_injective
    (AdjoinRoot.powerBasis hf).basis.equivFun (AdjoinRoot.powerBasis hf).basis.equivFun.injective
  let z (n:ℕ) := AdjoinRoot.mk F (X^(2^n))
  obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite z
  have h₀ : ∃ a r:ℕ, 0<r ∧ z a = z (a+r) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨a,b-a,by omega,by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨b,a-b,by omega,by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
  obtain ⟨k,r,hr,h⟩ := h₀
  have h₁ : F ∣ X^(2^k) - X^(2^(k+r)) := by
    rw [←AdjoinRoot.mk_eq_zero,map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨U,hU⟩ := h₁
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective φ (ZMod.ringHom_surjective φ) U
  let V : ℤ[X] := X^(2^k) - X^(2^(k+r)) - P*Q
  have hV : V.map φ = 0 := by
    rw [show V=X^(2^k)-X^(2^(k+r))-P*Q from rfl,Polynomial.map_sub,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_pow,map_X,Polynomial.map_mul,hQ,hU]
    exact sub_self _
  have hc : C (2:ℤ) ∣ V := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have hci := congrArg (fun W:Polynomial (ZMod 2) => W.coeff i) hV
    simp only [coeff_map,coeff_zero] at hci
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hci
  obtain ⟨R,hR⟩ := hc
  refine ⟨k,r,hr,Q,R,?_⟩
  rw [←hR]
  unfold V
  ring

theorem integral (P:ℤ[X]) {x:K₂} (hx:‖x‖=1) :
    ‖P.eval₂ (Int.castRingHom K₂) x‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [eval₂_add]; exact add_norm_le hp hq
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      norm_mul,norm_pow,hx,one_pow,mul_one]
    exact norm_intCast_le_one _ _

theorem test {P:ℤ[X]} {a r:ℕ} {Q R:ℤ[X]}
    (he : X^(2^a)-X^(2^(a+r))=P*Q+C 2*R)
    {x:K₂} (hx:‖x‖=1) {c:ℝ} (hc:1/2≤c)
    (hh:c<‖x^(2^a)-x^(2^(a+r))‖) :
    c < ‖P.eval₂ (Int.castRingHom K₂) x‖ := by
  have h := congrArg (fun T:ℤ[X]=>T.eval₂ (Int.castRingHom K₂) x) he
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_mul,eval₂_C] at h
  rw [map_ofNat] at h
  rw [h] at hh
  by_contra! hn
  apply (not_le.mpr hh)
  refine add_norm_le ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (integral Q hx)).trans hn
  · rw [norm_mul,two_norm]
    exact (mul_le_of_le_one_right (by norm_num) (integral R hx)).trans hc

variable {A : Type} [CommRing A] {p N q : ℕ} {f : Form p N}
    [IsDedekindDomain A] [Fintype (ClassGroup A)]
    (o : Oriented A f) {π : A →+* ZMod N} [NeZero N]
    (S:DyadicAt p π)
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {σ:ℂ →+* K₂} (hσ : ∀ a, σ (o.i a)=incl (S.e a))
include hσ

theorem powering (hm:p%8=7) (hd : 2∣N) (t:Label A) (k a:ℕ) :
    ‖point o S σ t (k+a)^(2^a)-point o S σ t k‖ ≤ 1/16 := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    have H := ih (k+1)
    have h : ‖point o S σ t k - (point o S σ t (k+1))^2‖ ≤ 1/16 :=
      down_step o S hσ hm hd _ t.1.property t.2 (k+1)
    let x := point o S σ t (k+1+a) ^ (2^a)
    let y := point o S σ t (k+1)
    have hy : ‖y‖ = 1 := point_norm o S hσ hm hd t _
    have hx : ‖x‖ = 1 := by unfold x; rw [norm_pow,point_norm o S hσ hm hd,one_pow]
    have hh : ‖x^2-y^2‖ ≤ 1/16 := by
      rw [show x^2-y^2=(x-y)*(x+y) by ring,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (add_norm_le hx.le hy.le)).trans H
    rw [show k+a.succ=k+1+a by omega,pow_succ (2:ℕ),pow_mul]
    change ‖x^2-point o S σ t k‖ ≤ 1/16
    rw [show x^2-point o S σ t k=(x^2-y^2)-(point o S σ t k-y^2) by ring]
    exact sub_norm_le hh h

theorem uniform (R : Reps A N q) (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    {P:ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0)
    {c:ℝ} (hc:c<1) :
    ∀ᶠ n in atTop, ∀ t:Label A,
      c < ‖P.eval₂ (Int.castRingHom K₂) (point o S σ t n)‖ := by
  obtain ⟨a,r,hr,Q,W,he⟩ := cycle hP
  let s := max c (1/2)
  have hs : s<1 := max_lt hc (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (drift o S hσ R hm hd hfans hr hs)
  filter_upwards [eventually_ge_atTop (k+(a+r))] with n hn t
  let l := n-(a+r)
  have hl : n=l+(a+r) := by unfold l;omega
  have h₀ := powering o S hσ hm hd t (l+r) a
  have h₁ := powering o S hσ hm hd t l (a+r)
  rw [show l+r+a=n by omega] at h₀
  rw [←hl] at h₁
  have ht : (1/16:ℝ) ≤ s := le_max_of_le_right (by norm_num)
  refine lt_of_le_of_lt (le_max_left c (1/2)) (test he (point_norm o S hσ hm hd t n)
    (le_max_right _ _) ?_)
  by_contra! h
  apply not_le.mpr (hk l (by unfold l;omega) t)
  have hh := sub_norm_le (h₀.trans ht) (h₁.trans ht)
  have hw := sub_norm_le h hh
  rw [show point o S σ t (l+r) - point o S σ t l =
      (point o S σ t n^(2^a) - point o S σ t n^(2^(a+r))) -
       ((point o S σ t n^(2^a) - point o S σ t (l+r)) -
        (point o S σ t n^(2^(a+r)) - point o S σ t l)) by ring]
  exact hw

theorem eventual_gauss (R : Reps A N q) (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    {P:ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0)
    {c:ℝ} (hc:c<1) :
    ∃ k:ℕ, ∀ n:ℕ, k≤n → ∀ I:Ideal A, Clean I 2 → ∀ u:ℤ_[2]ˣ,
      c < ‖P.eval₂ (Int.castRingHom K₂) (σ (cusp (Tate.Lat o S.e I u (n+2))))‖ := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (uniform o S hσ R hm hd hfans hP hc)
  exact ⟨k,fun n hn I hi u=>hk n hn (⟨I,hi⟩,u)⟩

#print axioms cycle
#print axioms integral
#print axioms test
#print axioms powering
#print axioms uniform
#print axioms eventual_gauss

end DotsCurve.Center.Receiver.CM.AxisPair.Drift

namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Return UpperHalfPlane Filter QSeries
open AstraQuadraticOrder
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
local notation "K₂" => ℂ_[2]

def Vertical (σ:ℂ→+*K₂) (N:ℕ) (z:ℍ) (P:Polynomial ℤ) (c:ℝ) : Prop :=
    (∀ k d:ℕ, ∀ho:Odd d, 2^k*d∣N → ‖σ (chartFn (stretch z k d ho))‖=1) ∧
    (∀ k d:ℕ, ∀ho:Odd d, 2^(k+1)*d∣N →
      ‖σ (chartFn (stretch z (k+1) d ho)) - σ (chartFn (stretch z k d ho))^2‖ ≤ 1/16) ∧
    (∀ d:ℕ, ∀ho:Odd d, d∣N →
      c < ‖P.eval₂ (Int.castRingHom K₂) (σ (chartFn (multiple z d ho)))‖)

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q : ℕ} {f : Form p N} (o : Oriented A f) {π : A →+* ZMod N}
    [NeZero N] (S:DyadicAt p π)
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {σ:ℂ →+* K₂} (hσ : ∀ a, σ (o.i a)=incl (S.e a))
include hσ

/-- One height threshold precedes the choice of the dyadic fibre, the
auxiliary prime, the ideal representatives, the label and its chart. -/
theorem vertical (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    {P:Polynomial ℤ} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0)
    {c:ℝ} (hc:c<1) :
    ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∀ (D:Fibre S.e o (n+1)) (I:Ideal A) (u:U (n+1))
      (y v:A) (z:ℍ), Clean I N → Fits D I u y v → o.i y=o.i (2*v)*(z:ℂ) →
      Vertical σ N z P c := by
  obtain ⟨R⟩ := reps_exist (A:=A) (NeZero.pos N) (show 0<1 by decide)
  obtain ⟨l,hl⟩ := Drift.eventual_gauss o S hσ R hm hd hfans hP hc
  refine ⟨max l N,?_⟩
  intro n hn D I u y v z hi hf hz
  have hN : N ≤ n := (le_max_right _ _).trans hn
  have he (k : ℕ) (hk:2^k∣N) : k ≤ n :=
    k.lt_two_pow_self.le.trans ((Nat.le_of_dvd (NeZero.pos N) hk).trans hN)
  have read (d:ℕ) (ho:Odd d) (hd':d∣N) : ∃ J:Ideal A, Clean J 2 ∧
      ∀ k:ℕ, 2^k∣N →
       chartFn (stretch z k d ho)=cusp (Tate.Lat o S.e J (Tate.lift u) (n+3-k)) := by
    obtain ⟨J,hJ,hj⟩ := hf.down hi hd hfans hz ho (dvd_trans hd' (dvd_mul_left _ _))
    refine ⟨J,hJ,fun k hk=>?_⟩
    have h := hj k hk ((he _ hk).trans (by omega))
    change chartFn _ = cusp ((descendant o S.e J u (n+3-k)).map o.i.toAddMonoidHom)
    rw [←inv_inv (cusp _),h.j]
    unfold chartFn Landing.jj
    rw [inv_div]
  refine ⟨?_,?_,?_⟩
  · intro k d ho hk
    obtain ⟨J,hJ,hj⟩ := read d ho (dvd_of_mul_left_dvd hk)
    have h₀ := dvd_of_mul_right_dvd hk
    have hh := he k h₀
    rw [hj _ h₀,show n+3-k=n+1-k+2 by omega]
    exact Drift.point_norm o S hσ hm hd (⟨J,hJ⟩,Tate.lift u) (n+1-k)
  · intro k d ho hk
    obtain ⟨J,hJ,hj⟩ := read d ho (dvd_of_mul_left_dvd hk)
    have h₀ := dvd_of_mul_right_dvd hk
    have hh := he _ h₀
    have h₁ : 2^k∣N := dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) h₀
    rw [hj _ h₀,hj _ h₁,show n+3-(k+1)=n+1-k+1 by omega,show n+3-k=n+1-k+2 by omega]
    exact down_step o S hσ hm hd J hJ (Tate.lift u) (n+1-k)
  · intro d ho hd'
    obtain ⟨J,hJ,hj⟩ := read d ho hd'
    have h₀ : multiple z d ho = stretch z 0 d ho := by
      apply UpperHalfPlane.ext
      change (d:ℂ)*z=(2:ℂ)^0*d*z
      rw [pow_zero,one_mul]
    rw [h₀,hj _ (by simp),Nat.sub_zero]
    exact hl (n+1) (by omega) J hJ (Tate.lift u)

#print axioms vertical
end DotsCurve.Center.Receiver.CM.AxisPair
end
