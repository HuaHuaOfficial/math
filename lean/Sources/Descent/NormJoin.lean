import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Extend a specialization to a new formal coordinate. This happens before
local denominators are removed. The receiving ring need not be reduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace DotsCurve.Center.Receiver.CM.QSeries.Cascade
open Polynomial
open scoped Classical
variable {R T B : Type} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T] [CommRing B]

theorem lower {H p : R[X]} (hH : H ≠ 0) (hp : p≠0) (h : H.natDegree ≤ p.natDegree) :
    let d := p.natDegree-H.natDegree
    let u := C H.leadingCoeff*p
    let v := C p.leadingCoeff*(X^d*H)
    u-v ≠ 0 → (u-v).natDegree < p.natDegree := by
  intro d u v hz
  have hn : H.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hH
  have hn' : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp
  have hx : (X:R[X])^d ≠ 0 := pow_ne_zero _ X_ne_zero
  have hu : u ≠ 0 := mul_ne_zero (mt C_eq_zero.mp hn) hp
  have hv : v ≠ 0 := mul_ne_zero (mt C_eq_zero.mp hn') (mul_ne_zero hx hH)
  have he : u.natDegree = p.natDegree := natDegree_C_mul hn
  have he' : v.natDegree = p.natDegree := by
    rw [show v=C p.leadingCoeff*(X^d*H) from rfl,natDegree_C_mul hn',
      natDegree_mul hx hH,natDegree_X_pow,Nat.sub_add_cancel h]
  have hm : u.degree=v.degree := by
    rw [degree_eq_natDegree hu,degree_eq_natDegree hv,he,he']
  have hl : u.leadingCoeff=v.leadingCoeff := by
    simp only [u,v,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,one_mul,mul_comm]
  exact lt_of_lt_of_eq (natDegree_lt_natDegree hz (degree_sub_lt_left hm hu hl)) he


theorem pseudos (I : Ideal R[X]) (hI : I ≠ ⊥) :
    ∃ H : R[X], H≠0 ∧ H∈I ∧ ∀ q ∈ I, ∃ c : R, c≠0 ∧ H ∣ C c*q := by
  have hex : ∃ n : ℕ, ∃ p : R[X], p≠0 ∧ p∈I ∧ p.natDegree=n := by
    obtain ⟨p,hp,hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_,p,hp0,hp,rfl⟩
  obtain ⟨H,hH,hHi,hHn⟩ := Nat.find_spec hex
  refine ⟨H,hH,hHi,?_⟩
  suffices aux : ∀ n : ℕ, ∀ q ∈ I, q.natDegree<n → ∃ c : R, c≠0 ∧ H∣C c*q from
    fun q hq => aux _ q hq (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro q hq hqn
    by_cases h0 : q=0
    · exact ⟨1,one_ne_zero,by rw [h0,mul_zero]; exact dvd_zero _⟩
    have hh : H.natDegree≤q.natDegree := hHn.le.trans (Nat.find_min' hex ⟨q,h0,hq,rfl⟩)
    let d := q.natDegree-H.natDegree
    let a := C H.leadingCoeff*q
    let b := C q.leadingCoeff*(X^d*H)
    have he : ∃ c : R, c≠0 ∧ H∣C c*(a-b) := by
      by_cases h : a-b=0
      · exact ⟨1,one_ne_zero,by rw [h,mul_zero]; exact dvd_zero _⟩
      exact ih _ (I.sub_mem (I.mul_mem_left _ hq)
        (I.mul_mem_left _ (I.mul_mem_left _ hHi)))
        ((lower hH h0 hh h).trans_le (Nat.le_of_lt_succ hqn))
    obtain ⟨c,hc,he⟩ := he
    have hb : H∣C c*b := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    refine ⟨c*H.leadingCoeff,mul_ne_zero hc (mt leadingCoeff_eq_zero.mp hH),?_⟩
    rw [map_mul,mul_assoc]
    rw [mul_sub] at he
    simpa only [sub_add_cancel] using dvd_add he hb

theorem peg {g h : R[X]} (φ : R →+* T) (hf : Function.Injective φ)
    (hg : g≠0)
    (a : R[X]) (ha : a≠0)
    (hg' : ∃ c : R, c≠0 ∧ a∣C c*g) (hh' : ∃ c : R, c≠0 ∧ a∣C c*h)
    (V : Finset T) (hv : g.natDegree≤V.card+1)
    (ht : ∀ t∈V, eval₂RingHom φ t g=0 ∧ eval₂RingHom φ t h≠0) :
    a.natDegree≤1 := by
  obtain ⟨c,hc,q,hq⟩ := hg'
  obtain ⟨e,he,u,hu⟩ := hh'
  have hq' : q≠0 := right_ne_zero_of_mul
    (hq ▸ mul_ne_zero (mt C_eq_zero.mp hc) hg)
  have ha' : ∀ t∈V, eval₂RingHom φ t a≠0 := by
    intro t hv' hz
    have h := congrArg (eval₂RingHom φ t) hu
    rw [map_mul,map_mul,hz,zero_mul,show eval₂RingHom φ t (C e)=φ e from eval₂_C ..] at h
    exact (ht t hv').2 ((mul_eq_zero.mp h).resolve_left (mt (map_eq_zero_iff _ hf).mp he))
  have hvq : V.val ≤ (q.map φ).roots := by
    apply (Multiset.le_iff_subset V.nodup).mpr
    intro t htv
    apply (mem_roots (mt (Polynomial.map_eq_zero_iff hf).mp hq')).mpr
    have h := congrArg (eval₂RingHom φ t) hq
    rw [map_mul,map_mul,(ht t htv).1,mul_zero] at h
    change (q.map φ).eval t=0
    rw [eval_map]
    exact (mul_eq_zero.mp h.symm).resolve_left (ha' t htv)
  have d1 : V.card ≤ q.natDegree :=
    (Multiset.card_le_card hvq).trans ((Polynomial.card_roots' _).trans natDegree_map_le)
  have d2 := congrArg Polynomial.natDegree hq
  rw [natDegree_mul ha hq',natDegree_C_mul hc] at d2
  omega

theorem relation (f : R →+* T) (x : T) (g : R →+* B) (y : B)
    (hu : ∀ a, a≠0 → IsUnit (g a))
    (H : R[X]) (hH : H≠0) (hx : eval₂RingHom f x H=0) (hy : eval₂RingHom g y H=0)
    (hmin : ∀ p : R[X], p≠0 → eval₂RingHom f x p=0 → H.natDegree ≤ p.natDegree)
    (p : R[X]) (hp : eval₂RingHom f x p=0) : eval₂RingHom g y p=0 := by
  let F := eval₂RingHom f x
  let G := eval₂RingHom g y
  have hC (r : R) : G (C r)=g r := eval₂_C ..
  suffices aux : ∀ n : ℕ, ∀ q : R[X], q.natDegree<n → F q=0 → G q=0 from
    aux _ p (Nat.lt_succ_self _) hp
  intro n
  induction n with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro q hq hf
    by_cases hq0 : q=0
    · rw [hq0,map_zero]
    let d := q.natDegree-H.natDegree
    let v := C H.leadingCoeff*q-C q.leadingCoeff*(X^d*H)
    have hv : G v=0 := by
      by_cases hv : v=0
      · rw [hv,map_zero]
      apply ih _ ((lower hH hq0 (hmin q hq0 hf) hv).trans_le (Nat.le_of_lt_succ hq))
      change F H=0 at hx
      rw [map_sub,map_mul,map_mul,map_mul,hf,hx,mul_zero,mul_zero,mul_zero,sub_zero]
    dsimp only [v] at hv
    change G H=0 at hy
    rw [map_sub,map_mul,map_mul,map_mul,hC,hy,mul_zero,mul_zero,sub_zero] at hv
    exact (hu _ (mt leadingCoeff_eq_zero.mp hH)).mul_right_inj.mp
      (hv.trans (mul_zero _).symm)

structure Port (T B : Type) [CommRing T] [CommRing B] where
  src : Subring T
  send : src →+* B
  unit : ∀ z, z ≠ 0 → IsUnit (send z)

namespace Port
variable (P : Port T B)

def ties (x : T) (y : B) : Prop := ∃ t : P.src, P.src.subtype t=x ∧ P.send t=y

def rolls (Q : Port T B) : Prop := ∀ a : P.src, Q.ties (P.src.subtype a) (P.send a)

theorem aligned {Q : Port T B} (h : P.rolls Q) {x : T} {y : B} (hxy : P.ties x y) :
    Q.ties x y := by
  obtain ⟨t,rfl,rfl⟩ := hxy
  exact h t

theorem install (x : T) (y : B)
    (H : P.src[X]) (hH : H≠0)
    (hx : eval₂RingHom P.src.subtype x H=0) (hy : eval₂RingHom P.send y H=0)
    (hmin : ∀ p : P.src[X], p≠0 → eval₂RingHom P.src.subtype x p=0 → H.natDegree ≤ p.natDegree) :
    ∃ Q : Port T B, P.rolls Q ∧ Q.ties x y ∧
      ∀ U : Subring T, P.src≤U → x∈U → Q.src≤U := by
  let f := eval₂RingHom P.src.subtype x
  let g := eval₂RingHom P.send y
  have hker : RingHom.ker f.rangeRestrict ≤ RingHom.ker g := by
    intro p hp
    exact relation _ _ _ _ P.unit H hH hx hy hmin p (congrArg Subtype.val (RingHom.mem_ker.mp hp))
  let v := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hker⟩
  have hv (p : P.src[X]) : v (f.rangeRestrict p)=g p := RingHom.liftOfSurjective_comp_apply _ _ _ p
  have ht (r : P.src) : f.range.subtype (f.rangeRestrict (C r)) = P.src.subtype r := eval₂_C ..
  have htv (r : P.src) : v (f.rangeRestrict (C r)) = P.send r := (hv _).trans (eval₂_C ..)
  have hu (z : f.range) (hz : z≠0) : IsUnit (v z) := by
    obtain ⟨p,rfl⟩ := f.rangeRestrict_surjective z
    letI := P.src.subtype.toAlgebra
    have ha : IsAlgebraic P.src x := ⟨H,hH,hx⟩
    have hb : IsAlgebraic P.src (f p) := Algebra.isAlgebraic_adjoin_singleton_iff.mpr ha _
      (aeval_mem_adjoin_singleton (p:=p) P.src x)
    have hn : f p ≠ 0 := fun hh => hz (Subtype.ext hh)
    obtain ⟨q,hq0,hq⟩ := hb.exists_coeff_ne_zero_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero hn)
    have hh : f (p*q.divX.comp p+C (q.coeff 0))=0 := by
      rw [map_add,map_mul,show f (q.divX.comp p) = aeval (f p) q.divX from eval₂_comp _ ,
        show f (C (q.coeff 0))=algebraMap P.src T (q.coeff 0) from eval₂_C ..]
      simpa only [map_add,map_mul,aeval_X,aeval_C,hq] using
        congrArg (aeval (f p)) (X_mul_divX_add q)
    have he : v (f.rangeRestrict (p*q.divX.comp p+C (q.coeff 0)))=0 :=
      (congrArg v (show f.rangeRestrict (p*q.divX.comp p+C (q.coeff 0))=0 from
        Subtype.ext hh)).trans (map_zero _)
    rw [map_add,map_mul,map_add,map_mul,htv,add_eq_zero_iff_eq_neg] at he
    apply isUnit_of_mul_isUnit_left (y:=v (f.rangeRestrict (q.divX.comp p)))
    rw [he]
    exact (P.unit _ hq0).neg
  refine ⟨⟨f.range,v,hu⟩,fun r => ⟨f.rangeRestrict (C r),ht r,htv r⟩,
    ⟨f.rangeRestrict X,eval₂_X ..,(hv _).trans (eval₂_X ..)⟩,?_⟩
  intro U hU hx' z hz
  obtain ⟨p,rfl⟩ := hz
  change f p∈U
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact U.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    rw [show f (C a)=P.src.subtype a from eval₂_C .., show f X=x from eval₂_X ..]
    exact U.mul_mem (hU a.property) (U.pow_mem hx' _)

theorem resolve {W : Type} [CommRing W] [IsDomain W] (φ : P.src →+* W)
    (hf : Function.Injective φ) (x : T) (y : B)
    (g h : P.src[X]) (hg : g ≠ 0)
    (h₀ : eval₂RingHom P.src.subtype x g=0) (h₁ : eval₂RingHom P.src.subtype x h=0)
    (h₂ : eval₂RingHom P.send y g=0) (h₃ : eval₂RingHom P.send y h=0)
    (V : Finset W) (hv : g.natDegree≤V.card+1)
    (ht : ∀ t∈V, eval₂RingHom φ t g=0 ∧ eval₂RingHom φ t h≠0) :
    ∃ Q : Port T B, P.rolls Q ∧ Q.ties x y ∧
      ∀ U : Subring T, P.src≤U → x∈U → Q.src≤U := by
  let I := RingHom.ker (eval₂RingHom P.src.subtype x) ⊓ RingHom.ker (eval₂RingHom P.send y)
  have hi : g ∈ I := ⟨h₀,h₂⟩
  have hj : h ∈ I := ⟨h₁,h₃⟩
  have hn : I ≠ ⊥ := fun he => hg (Ideal.mem_bot.mp (he ▸ hi))
  obtain ⟨a,ha,ha',hd⟩ := pseudos I hn
  have hd' := peg φ hf hg a ha (hd _ hi) (hd _ hj) V hv ht
  refine P.install x y a ha ha'.1 ha'.2 ?_
  intro p hp he
  apply hd'.trans
  by_contra! hx
  have he' := eq_C_of_natDegree_eq_zero (show p.natDegree=0 by omega)
  rw [he',show eval₂RingHom P.src.subtype x (C (p.coeff 0))=P.src.subtype (p.coeff 0)
    from eval₂_C ..] at he
  exact hp (he'.trans (by rw [show p.coeff 0=0 from Subtype.ext he,map_zero]))
end Port

#print axioms Port.resolve
#print axioms Port.install
end DotsCurve.Center.Receiver.CM.QSeries.Cascade