import DotsSample
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! The exact semistable companion of a sample, before any modularity
assertion.  The common sign is the sign of the square of the actual
quadratic Gauss sum, not an extra twist selected later. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey
open DotsParity WeierstrassCurve ZMod
open scoped Classical

variable {K d X Y T U V p:ℕ} {ε m:ℚ}

def B (U V:ℕ) : ℤ := χ₄ ((U*V:ℕ):ZMod 4) * (U*V:ℕ)
def A (T U V:ℕ) : ℤ := χ₄ ((U*V:ℕ):ZMod 4) * T
def H (d X Y U V:ℕ) : ℤ := -χ₄ ((U*V:ℕ):ZMod 4) * (d^2*X*Y:ℕ)

def model (b h:ℤ) : WeierstrassCurve ℤ :=
  ⟨1,(b-1)/4+8*h,0,(b+16*h)*h,0⟩

lemma sign (hz:¬2∣U*V) :
    (χ₄ ((U*V:ℕ):ZMod 4)=1 ∨ χ₄ ((U*V:ℕ):ZMod 4)= -1) ∧ B U V % 4=1 := by
  unfold B
  rw [χ₄_nat_eq_if_mod_four]
  rw [if_neg (mt (Nat.dvd_of_mod_eq_zero) hz)]
  split
  · refine ⟨Or.inl rfl,?_⟩
    rw [one_mul]
    omega
  · refine ⟨Or.inr rfl,?_⟩
    rw [neg_one_mul]
    omega

lemma invariants {a b h:ℤ} (hb:b%4=1) (ha:a=b+16*h) :
    (model b h).c₄=a^2-a*b+b^2 ∧ (model b h).Δ=(a*b*h)^2 := by
  have hd : 1^2+4*((b-1)/4+8*h)=b+32*h := by norm_num; omega
  subst a
  simp only [c₄,Δ,b₂,b₄,b₆,b₈,model,hd]
  constructor <;> ring

lemma criterion {F:Type*} [Field F] (a b h:F) (e:a=b+16*h)
    (hp:a≠0 ∨ b≠0) : (a*b*h)^2≠0 ∨ a^2-a*b+b^2≠0 := by
  refine or_iff_not_imp_left.mpr ?_
  intro h0
  have hz := eq_zero_of_pow_eq_zero (not_not.mp h0)
  rcases mul_eq_zero.mp hz with h'|h'
  · rcases mul_eq_zero.mp h' with h'|h'
    · rw [h']
      simpa using pow_ne_zero 2 (hp.resolve_left (not_not.mpr h'))
    · rw [h']
      simpa using pow_ne_zero 2 (hp.resolve_right (not_not.mpr h'))
  rw [h',mul_zero,add_zero] at e
  rw [e] at hp ⊢
  rw [←sq,sub_self,zero_add]
  exact pow_ne_zero 2 (or_self_iff.mp hp)

lemma frame (s:Sample K ε m) : ∃d X Y T U V, Frame d X Y T U V m := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hm,rfl⟩ := s
  exact ⟨_,_,_,_,_,_,(h.input plan hy hm).f⟩

lemma difference (s:Frame d X Y T U V m) :
    A T U V=B U V+16*H d X Y U V ∧ (A T U V:ℚ)=(B U V:ℚ)*m := by
  have hn : U*V≠0 := mul_ne_zero s.up.ne_zero s.vp.ne_zero
  have hb : ((U*V:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr hn
  have hh := s.lval
  rw [s.mval,eq_div_iff hb,sub_mul,one_mul,div_mul_cancel₀ _ hb] at hh
  have he : ((U*V:ℕ):ℤ) - T = 16*((d^2*X*Y:ℕ):ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast at hh ⊢
    linarith
  constructor
  · unfold A B H
    linear_combination -χ₄ ((U*V:ℕ):ZMod 4) * he
  unfold A B
  rw [s.mval,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  field_simp

abbrev curve (d X Y U V:ℕ) := model (B U V) (H d X Y U V)

lemma inv (s:Frame d X Y T U V m) :
    (curve d X Y U V).c₄ = (A T U V)^2-A T U V*B U V+(B U V)^2 ∧
    (curve d X Y U V).Δ = (A T U V*B U V*H d X Y U V)^2 :=
  invariants (sign s.zodd).2 (difference s).1

lemma control (s:Frame d X Y T U V m) (p:ℕ) [hp:Fact p.Prime] :
    ((curve d X Y U V).Δ:ZMod p) ≠ 0 ∨ ((curve d X Y U V).c₄:ZMod p) ≠ 0 := by
  rw [(inv s).2,(inv s).1]
  push_cast
  have e : (A T U V:ZMod p)=(B U V:ZMod p)+16*(H d X Y U V:ZMod p) := by
    rw [(difference s).1]
    push_cast <;> rfl
  apply criterion _ _ _ e
  have hn : (T:ZMod p)≠0 ∨ ((U*V:ℕ):ZMod p)≠0 := by
    by_contra! hf
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff T p).mp hf.1)
      ((ZMod.natCast_eq_zero_iff _ p).mp hf.2)
    rw [s.cpt.gcd_eq_one] at hd
    exact hp.out.not_dvd_one hd
  unfold A B
  rcases (sign s.zodd).1 with hs|hs <;> rw [hs] <;>
    simp only [one_mul, neg_one_mul, Int.cast_neg, Int.cast_natCast, neg_ne_zero] <;> exact hn

lemma odd_product (s:Frame d X Y T U V m) : ¬2∣d^2*X*Y := by
  intro h
  have hh : 2∣d*(d*X*Y) := by convert h using 1;ring
  exact Nat.prime_two.dvd_mul.mp hh |>.elim
    (fun h' => s.sold (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)) s.sold

lemma at_two (s:Frame d X Y T U V m) : ((curve d X Y U V).Δ:ZMod 2)≠0 := by
  have nt : (T:ZMod 2)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp s.todd
  have nu : ((U*V:ℕ):ZMod 2)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp s.zodd
  have nh : ((d^2*X*Y:ℕ):ZMod 2)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (odd_product s)
  rw [(inv s).2]
  unfold A B H
  rcases (sign s.zodd).1 with h|h <;>
    simp only [h,Int.cast_pow,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast] <;>
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) nt)
      (mul_ne_zero (by simp) nu)) (mul_ne_zero (by simp) nh))

#print axioms invariants
#print axioms criterion
#print axioms frame
#print axioms difference
#print axioms control
#print axioms at_two
end DotsCurve.Center.Receiver.Frey