import DotsLoomGerm

/-!
# The exact ghost map of a Jacobi germ

Use q d/dq instead of primitives so that all identities are over the
actual coefficient ring, without dividing by the index.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Loom.Jacobi.Germ
open PowerSeries
open scoped Classical

variable {R:Type} [CommRing R] {m:R}

def D (f:R⟦X⟧) : R⟦X⟧ := X * d⁄dX f
lemma D_add (f g:R⟦X⟧) : D (f+g)=D f+D g:=by simp only [D,map_add,mul_add]
lemma D_sub (f g:R⟦X⟧) : D (f-g)=D f-D g:=by simp only [D,map_sub,mul_sub]
lemma D_mul (f g:R⟦X⟧) : D (f*g)=D f*g+f*D g:=by
  simp only [D,Derivation.leibniz,smul_eq_mul]
  ring
lemma D_sq (f:R⟦X⟧) : D (f^2)=2*f*D f:=by rw [sq,D_mul];ring
lemma D_C (a:R) : D (C a)=0:=by simp [D]
lemma D_one : D (1:R⟦X⟧)=0:=by rw [←map_one C,D_C]
lemma D_coeff (f:R⟦X⟧) (n:ℕ) : coeff n (D f)=n*coeff n f:=by
  cases n with
  | zero => simp [D]
  | succ n =>
    rw [D,mul_comm,coeff_succ_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]
lemma D_pow (f:R⟦X⟧) (n:ℕ) : D (f^(n+1))=C (n+1:R)*f^n*D f:=by
  simp only [D,derivative_pow,Nat.add_sub_cancel,Nat.cast_succ,map_add,map_one,map_natCast]
  ring
lemma D_shift (f:R⟦X⟧) (p:ℕ) (hp:p≠0) :
    D (expand p hp f)=C (p:R)*expand p hp (D f):=by
  ext n
  rw [D_coeff,coeff_C_mul]
  by_cases h:p ∣ n
  · obtain ⟨k,rfl⟩:=h
    rw [coeff_expand_mul,coeff_expand_mul,D_coeff,Nat.cast_mul,mul_assoc]
  rw [coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h,mul_zero,mul_zero]

def θ (g:Germ m) : R⟦X⟧ :=D g.u * invOfUnit g.v 1

lemma θ_eq (g:Germ m) : g.v*θ g=D g.u:=by
  rw [θ,mul_left_comm,mul_invOfUnit _ _ g.sign,mul_one]

lemma θ_uniq (g:Germ m) (t:R⟦X⟧) (h:g.v*t=D g.u) : θ g=t := by
  have hu:IsUnit g.v:=isUnit_iff_constantCoeff.mpr (by rw [g.sign];exact isUnit_one)
  exact hu.mul_right_inj.mp (g.θ_eq.trans h.symm)

variable [IsDomain R] [CharZero R]

lemma D_v (g:Germ m) : D g.v=g.u*(2*C m*g.u^2-1-C m)*θ g := by
  have h:=congrArg D g.good
  unfold quartic at h
  simp only [D_mul,D_sub,D_one,D_sq,D_C,←g.θ_eq] at h
  have hv:g.v≠0:=(isUnit_iff_constantCoeff.mpr (by rw [g.sign];exact isUnit_one)).ne_zero
  have ht:(2:R⟦X⟧)≠0:=fun e=>two_ne_zero (by simpa only [map_ofNat,map_zero] using congrArg constantCoeff e : (2:R)=0)
  apply mul_left_cancel₀ (mul_ne_zero ht hv)
  linear_combination h

theorem θ_plus (g h:Germ m) : θ (g.plus h)=θ g+θ h:=by
  have H:=joined g h
  have Ha:=H.conic g.good h.good
  have Hb:=congrArg D H.fst
  simp only [D_mul,D_add,D_sub,D_one,D_sq,D_C,g.D_v,h.D_v,←g.θ_eq,←h.θ_eq] at Hb
  apply θ_uniq
  symm
  apply mul_left_cancel₀ H.denom
  linear_combination Hb - (θ g+θ h)*H.snd
    - C m*g.u*h.u*(θ g-θ h)*Ha - 2*C m*g.u*h.u*(g.plus h).u*θ h*H.fst

omit [IsDomain R] [CharZero R] in
lemma θ_opp (g:Germ m) : θ g.opp= -θ g :=by simp [θ,opp,D]

theorem θ_times (g:Germ m) (n:ℕ) : θ (g.times n)=C (n:R)*θ g :=by
  induction n with
  | zero=>simp [times,zero,θ,D]
  | succ n ih=>rw [times,θ_plus,ih,Nat.cast_succ,map_add,map_one,add_mul,one_mul]

theorem θ_mult (g:Germ m) (n:ℤ) : θ (g.mult n)=C (n:R)*θ g :=by
  cases n with
  | ofNat n=>rw [mult,θ_times,Int.ofNat_eq_natCast,Int.cast_natCast]
  | negSucc n=>rw [mult,θ_opp,θ_times,Int.cast_negSucc,Nat.cast_succ,map_neg,neg_mul]

omit [IsDomain R] [CharZero R] in
theorem θ_shift (g:Germ m) (p:ℕ) (hp:p≠0) :
    θ (g.shift p hp)=C (p:R)*expand p hp (θ g) := by
  apply θ_uniq
  change expand p hp g.v * _=D (expand p hp g.u)
  rw [D_shift,mul_left_comm,←map_mul,θ_eq]

def euler (p:ℕ) (hp:p≠0) (a:ℤ) (f:R⟦X⟧) :=
  f-C (a:R)*expand p hp f+C (p:R)*expand p hp (expand p hp f)

theorem θ_defect (g:Germ m) (p:ℕ) (hp:p≠0) (a:ℤ) :
    θ (g.defect p hp a)=C (p:R)*euler p hp a (θ g) := by
  simp only [defect,θ_plus,θ_opp,θ_mult,θ_times,θ_shift,map_mul,expand_C,euler]
  ring

/-- Substitute the universal branch at 0. The sign follows from
    preserving the constant term, not from a choice of square root. -/
theorem universal (g:Germ m) (h₂:IsUnit (2:R)) :
    ∃ (σ:R⟦X⟧→ₐ[R]R⟦X⟧) (B:R⟦X⟧), σ X=g.u ∧ θ g=σ B*D g.u := by
  obtain ⟨r,hr⟩:=through m h₂ (u:=X) constantCoeff_X
  let σ:R⟦X⟧→ₐ[R]R⟦X⟧:=substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' g.base)
  have hσ:σ X=g.u:=substAlgHom_X _
  have hc (a:R):σ (C a)=C a:=σ.commutes a
  have hs:constantCoeff (σ r.v)=1:=by
    rw [eq_shift_mul_X_add_const r.v,map_add,map_mul,hσ,hc,map_add,map_mul,g.base,
      mul_zero,zero_add,constantCoeff_C,r.sign]
  have hq:(σ r.v)^2=g.v^2:=by
    rw [←map_pow,r.good,g.good,hr]
    simp only [quartic,map_mul,map_sub,map_pow,map_one,hc,hσ]
  have he:σ r.v=g.v:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with eq|eq
    · exact eq
    rw [eq,map_neg,g.sign] at hs
    exact False.elim (two_ne_zero ((by linear_combination -hs) : (2:R)=0))
  refine ⟨σ,invOfUnit r.v 1,hσ,θ_uniq _ _ ?_⟩
  rw [←mul_assoc,←he,←map_mul,mul_invOfUnit _ _ r.sign,map_one,one_mul]

omit [IsDomain R] [CharZero R] in
private lemma single (p:R) (div:∀j:ℕ,(j+1:R)∣p^j)
    {u:R⟦X⟧} (hu:C p ∣ u) (c:R) (j n:ℕ) :
    p*n ∣ coeff n (C c*u^j*D u):=by
  obtain ⟨U,rfl⟩:=hu
  obtain ⟨b,hb⟩:=div j
  have he:C c*(C p*U)^j*D (C p*U)=C (p*c*b)*D (U^(j+1)):=by
    rw [D_mul,D_C,zero_mul,zero_add,mul_pow,←map_pow,hb,D_pow]
    simp only [map_mul]
    ring
  rw [he,coeff_C_mul,D_coeff]
  exact ⟨c*b*coeff n (U^(j+1)),by ring⟩

omit [IsDomain R] [CharZero R] in
lemma primitive_div (p:R) (div:∀j:ℕ,(j+1:R)∣p^j)
    (σ:R⟦X⟧→ₐ[R]R⟦X⟧) {u:R⟦X⟧} (hσ:σ X=u) (hu:C p∣u) (h0:constantCoeff u=0)
    (n k:ℕ) (B:R⟦X⟧) (j:ℕ) (hj:n<j+k) :
    p*n∣coeff n (σ B*u^j*D u) :=by
  induction k generalizing B j with
  | zero =>
    have h:X^j ∣ σ B*u^j*D u :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) _) _) _
    rw [X_pow_dvd_iff.mp h n (by omega)]
    exact dvd_zero _
  | succ k ih =>
    have hc (a:R):σ (C a)=C a:=σ.commutes a
    let T:=PowerSeries.mk fun l=>coeff (l+1) B
    have he:B=T*X+C (constantCoeff B):=eq_shift_mul_X_add_const B
    have hs:σ B*u^j*D u=σ T*u^(j+1)*D u+C (constantCoeff B)*u^j*D u:=by
      have hg:σ B=σ T*u+C (constantCoeff B):=by
        simpa only [map_add,map_mul,hσ,hc] using congrArg σ he
      rw [hg,pow_succ]
      ring
    rw [hs,map_add]
    exact dvd_add (ih T (j+1) (by omega)) (single p div hu _ _ _)

/-- The exact index n matters: the zero defect mod p has
    a *primitive* that is zero mod p, not only a zero differential. -/
theorem θ_div (g:Germ m) (h₂:IsUnit (2:R)) (p:R) (div:∀j:ℕ,(j+1:R)∣p^j)
    (hu:C p∣g.u) (n:ℕ) : p*n∣coeff n (θ g) :=by
  obtain ⟨σ,B,hσ,hθ⟩:=g.universal h₂
  rw [hθ]
  simpa only [pow_zero,mul_one] using primitive_div p div σ hσ hu g.base n (n+1) B 0 (by omega)

open Inert FrobProof TateImage

omit [IsDomain R] [CharZero R] in
lemma from_reduction {p:ℕ} (π:R→+*ZMod p) (ker:∀a:R,π a=0→(p:R)∣a)
    (f:R⟦X⟧) (h:PowerSeries.map π f=0) : C (p:R)∣f :=by
  have ha (n:ℕ):(p:R)∣coeff n f:=ker _ (by rw [←coeff_map,h,map_zero])
  choose s hs using ha
  refine ⟨PowerSeries.mk s,?_⟩
  ext n
  rw [coeff_C_mul,coeff_mk,hs]

/-- Local Frobenius congruences for the *actual* Legendre trace over the
    coefficient ring of the germ, in every degree simultaneously. -/
theorem true_euler {p:ℕ} [fp:Fact p.Prime] (hp:2<p) (π:R→+*ZMod p)
    (ker:∀a:R,π a=0→(p:R)∣a) (h₂:IsUnit (2:R))
    (div:∀j:ℕ,(j+1:R)∣(p:R)^j) {A:ℚ} (hμ:π m=muBar A p) (hgood:(E (muBar A p)).Δ≠0)
    (g:Germ m) (n:ℕ) :
    (n:R) ∣ coeff n (euler p fp.out.ne_zero (pointTrace A p) (θ g)) := by
  have h:=actual_zero π hp hμ hgood g
  have hd:=θ_div _ h₂ _ div (from_reduction π ker _ h) n
  rw [θ_defect,coeff_C_mul] at hd
  obtain ⟨b,hb⟩:=hd
  rw [mul_assoc] at hb
  exact ⟨b,mul_left_cancel₀ (Nat.cast_ne_zero.mpr fp.out.ne_zero) hb⟩

#print axioms θ_plus
#print axioms θ_defect
#print axioms universal
#print axioms θ_div
#print axioms true_euler
end DotsCurve.Loom.Jacobi.Germ
end
