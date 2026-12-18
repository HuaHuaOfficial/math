import ReceiverSplitUnit

/-! CP919–924. If a collection of labels is closed under all rotations,
a free action on the *values* forces divisibility of the number of labels
counted with multiplicity. No arbitrary realization of an action on the
labels is needed; one permutation for each element suffices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open scoped Classical
variable {U X D:Type*} [Group U]

def wheel (T:U→X→X) (x:X) : Set X:=Set.range (fun u=>T u x)

theorem rotate {T:U→X→X} {x:X}
    (ht:∀u v,T u (T v x)=T (u*v) x) (v:U) :
    wheel T (T v x)=wheel T x:=by
  ext t
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*v,(ht u v).symm⟩
  rintro ⟨u,rfl⟩
  exact ⟨u*v⁻¹,by change T _ _=T u x;rw [ht,inv_mul_cancel_right]⟩

def mark (T:U→X→X) (x:X):ℕ:=
  if x=(show (wheel T x).Nonempty from ⟨T 1 x,1,rfl⟩).some then 1 else 0

private theorem tip {A B:Set X} (h:A=B) (hA:A.Nonempty) (hB:B.Nonempty) :
    hA.some=hB.some:=by subst B;rfl

theorem one_per_turn [Fintype U] {T:U→X→X} {x:X}
    (ht:∀u v,T u (T v x)=T (u*v) x)
    (hi:Function.Injective (fun u=>T u x)) :
    (∑u,mark T (T u x))=1:=by
  let B:(wheel T x).Nonempty:=⟨T 1 x,1,rfl⟩
  obtain ⟨u,hu⟩:=B.some_mem
  change T u x=B.some at hu
  have he (w:U): mark T (T w x)=if w=u then 1 else 0:=by
    have ha : (show (wheel T (T w x)).Nonempty from ⟨T 1 _,1,rfl⟩).some=B.some:=
      tip (rotate ht w) _ _
    unfold mark
    rw [ha,←hu]
    have hu' : T w x=T u x ↔ w=u := hi.eq_iff
    simp only [hu']
  simp_rw [he]
  simp

theorem counted [Fintype U] [Fintype D] {T:U→X→X} (f:D→X) (P:D→Prop) [DecidablePred P]
    (ht:∀d u v,T u (T v (f d))=T (u*v) (f d))
    (hi:∀d,Function.Injective (fun u=>T u (f d)))
    (hm:∀u,∃τ:Equiv.Perm D,∀d,(P (τ d)↔P d) ∧ T u (f d)=f (τ d)) :
    Fintype.card U ∣ ∑d, if P d then 1 else (0:ℕ):=by
  let V (x:X) (d:D) := if P d then mark T x else 0
  have row (u:U): (∑d,V (T u (f d)) d)=∑d,V (f d) d:=by
    obtain ⟨τ,hτ⟩:=hm u
    conv_rhs => rw [←Equiv.sum_comp τ]
    exact Finset.sum_congr rfl (fun j _=>by simp only [V,(hτ j).1,(hτ j).2])
  have col (d:D): (∑u,V (T u (f d)) d)=(if P d then 1 else 0):=by
    by_cases hp:P d
    · simpa only [V,hp,ite_true] using one_per_turn (ht d) (hi d)
    simp [V,hp]
  refine ⟨∑d,V (f d) d,?_⟩
  simp_rw [←col]
  rw [Finset.sum_comm]
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP925–931. The multiplicity from the two signs is exactly two,
also at level one. The class number can be odd without choosing
a distinguished lift in each sign pair. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Return AstraSelmer G5.AstraFrob
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] {n:ℕ}

theorem two_signs {B:Type*} [AddCommMonoid B] (u:U n) (y:B) :
    (∑t:U n,if Dyadic.digit n t=Dyadic.digit n u then y else 0)=y+y:=by
  have hx (t:U n) : (if Dyadic.digit n t=Dyadic.digit n u then y else 0)=
      (if t=u then y else 0)+(if t= -u then y else 0):=by
    simp only [digit_fibre]
    by_cases h:t=u
    · subst t;simp [no_sign_fixed]
    simp [h]
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  simp

theorem two_per_class (a:ClassGroup A→ℤ_[2]) (i:M n) :
    (∑d:Disk A n, if coord a d=i then 1 else (0:ℕ))=
      Fintype.card (ClassGroup A)*2:=by
  unfold Disk
  rw [Fintype.sum_prod_type]
  have row (c:ClassGroup A):
      (∑t:U n, if coord a (c,t)=i then 1 else (0:ℕ))=2:=by
    obtain ⟨u,hu⟩:=digit_onto n (red n (a c)-i)
    have h (t:U n) :coord a (c,t)=i ↔ Dyadic.digit n t=Dyadic.digit n u:=by
      change red n (a c)-Dyadic.digit n t=i ↔ _
      rw [hu]
      constructor <;> intro e <;> linear_combination -e
    simp_rw [h]
    exact two_signs u 1
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem orbit_not_quiet {X:Type*} (a:ClassGroup A→ℤ_[2])
    (hh:Odd (Fintype.card (ClassGroup A))) (x:Disk A 1→X)
    (T:U 1→X→X)
    (ht:∀d u v,T u (T v (x d))=T (u*v) (x d))
    (hi:∀d,Function.Injective (fun u=>T u (x d)))
    (hm:∀u,∃τ:Equiv.Perm (Disk A 1),∀d,coord a (τ d)=coord a d ∧ T u (x d)=x (τ d)) :
    False:=by
  have hc:=counted (T:=T) x (fun d=>coord a d=0) ht hi (by
    intro u
    obtain ⟨τ,hτ⟩:=hm u
    exact ⟨τ,fun d=>⟨by rw [(hτ d).1],(hτ d).2⟩⟩)
  have he:Fintype.card (U 1)=4:=by
    rw [ZMod.card_units_eq_totient]
    decide
  rw [two_per_class,he] at hc
  obtain ⟨j,hj⟩:=hh
  omega

variable {B:Type*} [AddCommMonoid B] {D:Type*} [Fintype D]

theorem weighted (C:D→M n) (W:M n≃M n) (G:M n→D→B)
    (τ:U n→Equiv.Perm D) (h:∀u d,C (τ u d)=C d+W (Dyadic.digit n u)) :
    (∑u:U n,∑d:D,if C d=0 then G (W (Dyadic.digit n u)) (τ u d) else 0)=
      (∑d:D,G (C d) d)+(∑d:D,G (C d) d):=by
  have step (u:U n):
      (∑d:D,if C d=0 then G (W (Dyadic.digit n u)) (τ u d) else 0)=
        ∑d:D,if Dyadic.digit n u=W.symm (C d) then G (C d) d else 0:=by
    conv_rhs => rw [←Equiv.sum_comp (τ u)]
    refine Finset.sum_congr rfl fun d _=>?_
    simp only [Equiv.eq_symm_apply,h]
    by_cases hc:C d=0
    · simp [hc]
    have hne : W (Dyadic.digit n u)≠C d+W (Dyadic.digit n u):=by
      intro e
      exact hc (add_right_cancel (e.symm.trans (zero_add _).symm))
    rw [if_neg hc,if_neg hne]
  simp_rw [step]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _=>?_
  obtain ⟨u,hu⟩:=digit_onto n (W.symm (C d))
  rw [←hu]
  exact two_signs u (G (C d) d)

#print axioms rotate
#print axioms one_per_turn
#print axioms counted
#print axioms two_signs
#print axioms two_per_class
#print axioms orbit_not_quiet
#print axioms weighted
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP932–940. Calibration of the actual dyadic direction. Congruence of
actions at every finite level implies a *single* multiplier over ℤ₂.
Its oddness is detected before lifting, by the full order-eight orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

variable {B:ℤ_[2]ˣ→ℤ_[2]}

theorem vanish_minus (hm:∀u v,B (u*v)=B u+B v) :
    B 1=0 ∧ ∀u,B (-u)=B u:=by
  have h₀:B 1=0:=by
    have e:=hm 1 1
    rw [one_mul] at e
    exact add_left_cancel ((add_zero _).trans e).symm
  have h:B (-1)=0:=by
    have e:=hm (-1) (-1)
    rw [neg_mul_neg,one_mul,h₀,←two_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  exact ⟨h₀,fun u=>by rw [←neg_one_mul u,hm,h,zero_add]⟩

theorem calibrated (hm:∀u v,B (u*v)=B u+B v)
    (hc:∀n:ℕ,∀u v:ℤ_[2]ˣ,red (n+2) u.val=red (n+2) v.val→ red n (B u)=red n (B v))
    (hu:∃u,red 1 (B u)≠0) :
    ∃c:ℤ_[2]ˣ,∀u,B u=c.val*log4 u:=by
  let g : ℤ_[2]ˣ:=(odd_unit (u:=5) ⟨2,by ring⟩).unit
  have h₅:IsUnit (log4 g):=by
    apply unit_at_top (n:=1) (by decide)
    apply (show ∀ z:ZMod 2,z≠0→IsUnit z from fun _ h=>isUnit_iff_ne_zero.mpr h)
    rw [Ne,kernel,not_or]
    constructor <;> intro he <;> apply_fun Units.val at he <;>
      change red 3 5=_ at he <;> rw [map_ofNat] at he
    · exact (by decide : (5:ZMod 8)≠1) he
    · exact (by decide : (5:ZMod 8)≠ -1) he
  have hl (u:ℤ_[2]ˣ) (d:ℕ) :
      B (u^d)=B u*d ∧ log4 (u^d)=log4 u*d:=by
    induction d with
    | zero =>
      rw [pow_zero,Nat.cast_zero,mul_zero,mul_zero,(vanish_minus hm).1]
      have e:=log4_mul 1 1
      rw [one_mul] at e
      exact ⟨rfl,add_left_cancel ((add_zero _).trans e).symm⟩
    | succ j ih =>
      rw [pow_succ,hm,log4_mul,ih.1,ih.2,Nat.cast_succ,mul_add,mul_add,mul_one,mul_one]
      exact ⟨rfl,rfl⟩
  have he (u:ℤ_[2]ˣ) : B u*log4 g=B g*log4 u:=by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨a,ha⟩:=((h₅.map (red n)).dvd: red n (log4 g)∣red n (log4 u))
    have hlog:red n (log4 u)=red n (log4 (g^a.val)):=by
      rw [(hl g _).2,map_mul,map_natCast,ZMod.natCast_zmod_val,ha]
    have hB:red n (B u)=red n (B (g^a.val)):=by
      rw [←digit_red,←digit_red,digit_fibre] at hlog
      rcases hlog with h|h
      · exact hc n u _ (congrArg Units.val h)
      have hn : redU (n+2) u=redU (n+2) (-(g^a.val)):=by
        rw [h]
        apply Units.ext
        exact (map_neg (red (n+2)) (↑(g^a.val):ℤ_[2])).symm
      exact (hc n u _ (congrArg Units.val hn)).trans
        (congrArg (red n) ((vanish_minus hm).2 _))
    change red n _=red n _
    rw [map_mul,map_mul,hB,hlog,(hl g _).1,(hl g _).2,map_mul,map_mul]
    ring
  obtain ⟨c,hdiv⟩:=(h₅.dvd : log4 g ∣ B g)
  have hfactor (u:ℤ_[2]ˣ): B u=c*log4 u:=by
    apply mul_right_cancel₀ h₅.ne_zero
    rw [he,hdiv]
    ring
  have hunit:IsUnit c:=by
    apply unit_at_top (n:=1) (by decide)
    apply (show ∀ z:ZMod 2,z≠0→IsUnit z from fun _ h=>isUnit_iff_ne_zero.mpr h)
    intro h
    obtain ⟨u,hu⟩:=hu
    rw [hfactor,map_mul,h,zero_mul] at hu
    exact hu rfl
  exact ⟨hunit.unit,hfactor⟩

#print axioms vanish_minus
#print axioms calibrated
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end