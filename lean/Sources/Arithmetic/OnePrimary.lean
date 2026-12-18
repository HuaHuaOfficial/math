import AstraOneFour
import AstraSqrtTwoPrimitive

/-! A primary radical at the single allowed dyadic place. The
integer generator has norm minus the companion prime. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

theorem i_int (g : GI) (a : ℤ) : g • (a:ZI)=(a:ZI) :=
  map_intCast (MulSemiringAction.toRingHom GI ZI g) a

structure PrimaryPair (d : ℕ) (a b : ℤ) (δ ω y : ZI) : Prop where
  prime : d.Prime
  mod8 : d%8=7
  root : δ^2= -(d:ZI)
  omega : 2*ω=1+δ
  norm : a^2-2*b^2= -(d:ℤ)
  pos : 0<b
  am : a ≡ 1 [ZMOD 4]
  bm : b ≡ 0 [ZMOD 4]
  eq : 2*y^2=(a:ZI)+δ

namespace PrimaryPair
variable {d : ℕ} {a b : ℤ} {δ ω y z : ZI} {c : GI}

theorem exists_pair (hd : d.Prime) (hm : d%8=7)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (hn : a^2-2*b^2= -(d:ℤ)) (hb : 0<b)
    (ha4 : a ≡ 1 [ZMOD 4]) (hb4 : b ≡ 0 [ZMOD 4]) :
    ∃ y, PrimaryPair d a b δ ω y := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ha4.symm
  obtain ⟨y,hy⟩ := ZI_pow (p:=2) (ω+2*k)
  have hx : (a:ZI)-1=4*k := by exact_mod_cast hk
  refine ⟨y,hd,hm,hr,hw,hn,hb,ha4,hb4,?_⟩
  rw [hy]
  linear_combination hw - hx

variable (P : PrimaryPair d a b δ ω y)
include P

theorem norm_zi : (a:ZI)^2-2*(b:ZI)^2= -(d:ZI) := by
  have h := congrArg (fun t : ℤ => (t:ZI)) P.norm
  push_cast at h
  exact h

theorem fixed_sq (g : base δ) : g.val • y^2=y^2 := by
  apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
  rw [show (2:ZI)*(g.val • y^2)=g.val • (2*y^2) by
    rw [i_mul,show g.val • (2:ZI)=2 from i_nat _ 2],P.eq,smul_add,i_int,
    show g.val • δ=δ from g.property]

theorem other_sq (hc : c ∉ base δ) : 2*(c • y)^2=(a:ZI)-δ := by
  rw [←i_pow,show (2:ZI)*(c • y^2)=c • (2*y^2) by
    rw [i_mul,show c • (2:ZI)=2 from i_nat _ 2],P.eq,smul_add,i_int,
    outside_neg P.root hc,sub_eq_add_neg]

theorem sum_sq (hc : c ∉ base δ) : y^2+(c • y)^2=(a:ZI) := by
  apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
  linear_combination P.eq + P.other_sq hc

theorem product_sq (hc : c ∉ base δ) : 2*(y*(c • y))^2=(b:ZI)^2 := by
  apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
  rw [show 2*(2*(y*(c • y))^2)=(2*y^2)*(2*(c • y)^2) by ring,P.eq,P.other_sq hc]
  linear_combination P.norm_zi - P.root

theorem product_sign (hc : c ∉ base δ) (hz : z^2=2) :
    2*(y*(c • y))=(b:ZI)*z ∨ 2*(y*(c • y))= -((b:ZI)*z) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow,mul_pow (b:ZI),hz]
  linear_combination 2 * P.product_sq hc

theorem ne_zero (hc : c ∉ base δ) : y≠0 := by
  have hn : (b:ZI)≠0 := Int.cast_ne_zero.mpr P.pos.ne'
  intro he
  have hp := P.product_sq hc
  simp [he] at hp
  exact pow_ne_zero 2 hn hp.symm

theorem coprime (Q : Ideal ZI) [hQ : Q.IsPrime]
    (ha : (a:ZI) ∈ Q) (hb : (b:ZI) ∈ Q) : False := by
  have h := (AstraSqrtTwo.primitive_prime (a:=a) (b:=b) P.prime (by
    rw [P.norm,Int.natAbs_neg,Int.natAbs_natCast])).1
  have h1 : (1:ℤ)=a*a.gcdA b+b*a.gcdB b := by
    simpa only [h,Int.natCast_one] using Int.gcd_eq_gcd_ab a b
  have h2 : (1:ZI)=(a:ZI)*(a.gcdA b:ZI)+(b:ZI)*(a.gcdB b:ZI) := by exact_mod_cast h1
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one,h2]
  exact Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_right _ hb)

end PrimaryPair
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.PrimaryPair.exists_pair
#print axioms G5.AstraOnePlace.PrimaryPair.product_sign
#print axioms G5.AstraOnePlace.PrimaryPair.coprime

