import ReciprocalSums.PrimeValues.PrimeCount
import ReciprocalSums.Descent.FreyCurves.Model
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The trace of the integral companion, at all odd primes away from its twist
We count all affine solutions, including the singular point in bad
reduction.  The formulas at a node are consequences, not supplied
signs. No choice of a square root enters the finite field comparison.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage Finset ZMod
open scoped Classical

variable {q U V : ℕ} [hq:Fact q.Prime]

def naked (u:ZMod q) : ℤ :=
  -(∑ x:ZMod q, quadraticChar (ZMod q) (x*(x-1)*(x-u)))

def raw (W:WeierstrassCurve ℤ) (q:ℕ) [Fact q.Prime] : ℤ :=
  -(∑ x:ZMod q, quadraticChar (ZMod q)
    ((((W.a₁:ZMod q)*x+W.a₃)^2)+4*(x^3+W.a₂*x^2+W.a₄*x+W.a₆)))

private def chart (u:ZMod q) (hd:(E u).Δ ≠ 0) :
    ReciprocalSums.EllipticCurves.Points u ≃ Option (Σ x:ZMod q,{y:ZMod q // y^2=x*(x-1)*(x-u)}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x,y,ReciprocalSums.EllipticCurves.equation.mp
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mpr h)⟩
  invFun
    | none => .zero
    | some ⟨x,y,h⟩ => .some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
        (ReciprocalSums.EllipticCurves.equation.mpr h))
  left_inv P := by cases P <;> rfl
  right_inv P := by rcases P with _|⟨x,y,h⟩ <;> rfl

lemma naked_good (ho:q≠2) (m:ℚ) (hd:(E (muBar m q)).Δ≠0) :
    naked (muBar m q)=pointTrace m q := by
  have hs (x:ZMod q) :
      (Fintype.card {y:ZMod q // y^2=x*(x-1)*(x-muBar m q)} : ℤ)=
        quadraticChar (ZMod q) (x*(x-1)*(x-muBar m q))+1 := by
    have h:=quadraticChar_card_sqrts ((ringChar_zmod_n q).substr ho) (x*(x-1)*(x-muBar m q))
    rw [Set.toFinset_card] at h
    exact h
  unfold pointTrace pointCount naked
  rw [Nat.card_congr (chart _ hd),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma,
      Nat.cast_add,Nat.cast_sum]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  push_cast
  ring

private lemma naked_node (ho:q≠2) (a b:ZMod q) :
    -(∑ x:ZMod q, quadraticChar (ZMod q) ((x-a)^2*(x-b)))=quadraticChar (ZMod q) (a-b) := by
  let χ:=quadraticChar (ZMod q)
  have h (x:ZMod q) : χ ((x-a)^2*(x-b))=χ (x-b)-(if x=a then χ (a-b) else 0) := by
    by_cases ha:x=a
    · simp [ha,χ]
    rw [map_mul,quadraticChar_sq_one' (sub_ne_zero.mpr ha),one_mul,ite_eq_right ha,sub_zero]
  have hz : ∑ x:ZMod q, χ (x-b)=0 :=
    (Fintype.sum_equiv (Equiv.subRight b) _ χ (fun _=>rfl)).trans
      (quadraticChar_sum_zero ((ringChar_zmod_n q).substr ho))
  change -(∑ x:ZMod q, χ ((x-a)^2*(x-b)))=χ (a-b)
  simp_rw [h]
  rw [sum_sub_distrib,hz]
  simp

lemma naked_zero (ho:q≠2) : naked (0:ZMod q)=quadraticChar (ZMod q) (-1) := by
  simp only [naked,show ∀x:ZMod q,x*(x-1)*(x-0)=(x-0)^2*(x-1) by intro x;ring]
  rw [naked_node ho,zero_sub]

lemma naked_one (ho:q≠2) : naked (1:ZMod q)=1 := by
  simp only [naked,show ∀x:ZMod q,x*(x-1)*(x-1)=(x-1)^2*(x-0) by intro x;ring]
  rw [naked_node ho,sub_zero,map_one]

private lemma sign_value (ho:q≠2) [hu:Fact U.Prime] (huo:U≠2) :
    legendreSym q (χ₄ (U:ZMod 4)*U)=legendreSym U q := by
  have hu' : U%2=1:=hu.out.eq_two_or_odd.resolve_left huo
  have hq' : q%2=1:=hq.out.eq_two_or_odd.resolve_left ho
  rw [legendreSym.mul,χ₄_eq_neg_one_pow hu',legendreSym.quadratic_reciprocity' ho huo,
    pow_mul]
  congr 1
  simp only [legendreSym,Int.cast_pow,map_pow]
  have hn : quadraticChar (ZMod q) ((-1:ℤ):ZMod q)=(-1:ℤ)^(q/2):=
    (legendreSym.at_neg_one ho).trans (χ₄_eq_neg_one_pow hq')
  rw [hn]

lemma character_B (ho:q≠2) [Fact U.Prime] [Fact V.Prime] (hu:U≠2) (hv:V≠2) :
    quadraticChar (ZMod q) (B U V:ZMod q)=
      quadraticChar (ZMod U) q * quadraticChar (ZMod V) q := by
  have he : B U V=χ₄ (U:ZMod 4)*U*(χ₄ (V:ZMod 4)*V) := by
    simp only [B,Nat.cast_mul,map_mul];ring
  change legendreSym q (B U V)=_
  rw [he,legendreSym.mul,sign_value ho hu,sign_value ho hv]
  simp only [legendreSym,Int.cast_natCast]

lemma two_nz (ho:q≠2) : (2:ZMod q)≠0 := by
  have hi:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp ho
  simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hi

lemma raw_model (ho:q≠2) {b h:ℤ} (hs:b%4=1) (hb:(b:ZMod q)≠0) :
    raw (model b h) q=quadraticChar (ZMod q) (b:ZMod q)*naked (((b+16*h:ℤ):ZMod q)/(b:ZMod q)) := by
  have h₄ : (4:ZMod q)≠0:=by
    rw [show (4:ZMod q)=2^2 by norm_num];exact pow_ne_zero _ (two_nz ho)
  have hm : 4*(((b-1)/4:ℤ):ZMod q)=(b:ZMod q)-1 := by
    have ht:=congrArg (fun z:ℤ=>(z:ZMod q)) (show 4*((b-1)/4)=b-1 by omega)
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_ofNat] using ht
  let e := ((Equiv.mulLeft₀ (4:ZMod q) h₄).trans
    (Equiv.addRight ((b+16*h:ℤ):ZMod q))).trans (Equiv.mulRight₀ _ (inv_ne_zero hb))
  rw [raw,naked,mul_neg]
  congr 1
  rw [mul_sum]
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  let y:ZMod q := (4*x+((b+16*h:ℤ):ZMod q))/(b:ZMod q)
  have hy:e x=y:=by
    change (4*x+((b+16*h:ℤ):ZMod q))*(b:ZMod q)⁻¹ = _
    exact (div_eq_mul_inv _ _).symm
  have hc:=quadraticChar_sq_one' (div_ne_zero hb h₄)
  change _=quadraticChar (ZMod q) (b:ZMod q) * quadraticChar (ZMod q) (e x*(e x-1)*(e x-(((b+16*h:ℤ):ZMod q)/(b:ZMod q))))
  rw [hy]
  conv_rhs => rw [←map_mul,←one_mul (quadraticChar (ZMod q) _),←hc,←map_mul]
  congr 1
  simp only [model,Int.cast_zero,Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  calc
    _=4*x^3+((b:ZMod q)+32*(h:ZMod q))*x^2+4*((b:ZMod q)+16*(h:ZMod q))*(h:ZMod q)*x := by
      linear_combination x^2*hm
    _=_ := by
      dsimp [y]
      push_cast
      field_simp
      ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey
