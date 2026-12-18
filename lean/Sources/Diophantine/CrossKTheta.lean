import DotsCrossKBranch
import DotsLoomGhost

/-! Pullback of the two-root invariant differential under the actual Jacobi operation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Jacobi.Germ
open PowerSeries
open DotsCurve.Loom.Jacobi.Germ (D D_add D_sub D_mul D_sq D_C D_one D_shift euler primitive_div)
open scoped Classical
variable {R:Type} [CommRing R] {l m:R}

def θ (g:Germ l m) : R⟦X⟧ :=D g.u * invOfUnit g.v 1

lemma θ_eq (g:Germ l m) : g.v*θ g=D g.u:=by
  rw [θ,mul_left_comm,mul_invOfUnit _ _ g.sign,mul_one]

lemma θ_uniq (g:Germ l m) (t:R⟦X⟧) (h:g.v*t=D g.u) : θ g=t := by
  have hu:IsUnit g.v:=isUnit_iff_constantCoeff.mpr (by rw [g.sign];exact isUnit_one)
  exact hu.mul_right_inj.mp (g.θ_eq.trans h.symm)

variable [IsDomain R] [CharZero R]

lemma D_v (g:Germ l m) : D g.v=g.u*(2*C l*C m*g.u^2-C l-C m)*θ g := by
  have h:=congrArg D g.good
  unfold quartic at h
  simp only [D_mul,D_sub,D_one,D_sq,D_C,←g.θ_eq] at h
  have hv:g.v≠0:=(isUnit_iff_constantCoeff.mpr (by rw [g.sign];exact isUnit_one)).ne_zero
  have ht:(2:R⟦X⟧)≠0:=fun e=>two_ne_zero (by simpa only [map_ofNat,map_zero] using congrArg constantCoeff e : (2:R)=0)
  apply mul_left_cancel₀ (mul_ne_zero ht hv)
  linear_combination h

theorem θ_plus (g h:Germ l m) : θ (g.plus h)=θ g+θ h:=by
  have H:=joined g h
  have Ha:=H.conic g.good h.good
  have Hb:=congrArg D H.fst
  simp only [D_mul,D_add,D_sub,D_one,D_sq,D_C,g.D_v,h.D_v,←g.θ_eq,←h.θ_eq] at Hb
  apply θ_uniq
  symm
  apply mul_left_cancel₀ H.denom
  linear_combination Hb - (θ g+θ h)*H.snd
    - C l*C m*g.u*h.u*(θ g-θ h)*Ha - 2*C l*C m*g.u*h.u*(g.plus h).u*θ h*H.fst

omit [IsDomain R] [CharZero R] in
lemma θ_opp (g:Germ l m) : θ g.opp= -θ g :=by simp [θ,opp,D]

theorem θ_times (g:Germ l m) (n:ℕ) : θ (g.times n)=C (n:R)*θ g :=by
  induction n with
  | zero=>simp [times,zero,θ,D]
  | succ n ih=>rw [times,θ_plus,ih,Nat.cast_succ,map_add,map_one,add_mul,one_mul]

theorem θ_mult (g:Germ l m) (n:ℤ) : θ (g.mult n)=C (n:R)*θ g :=by
  cases n with
  | ofNat n=>rw [mult,θ_times,Int.ofNat_eq_natCast,Int.cast_natCast]
  | negSucc n=>rw [mult,θ_opp,θ_times,Int.cast_negSucc,Nat.cast_succ,map_neg,neg_mul]

omit [IsDomain R] [CharZero R] in
theorem θ_shift (g:Germ l m) (p:ℕ) (hp:p≠0) :
    θ (g.shift p hp)=C (p:R)*expand p hp (θ g) := by
  apply θ_uniq
  change expand p hp g.v * _=D (expand p hp g.u)
  rw [D_shift,mul_left_comm,←map_mul,θ_eq]

theorem θ_defect (g:Germ l m) (p:ℕ) (hp:p≠0) (a:ℤ) :
    θ (g.defect p hp a)=C (p:R)*euler p hp a (θ g) := by
  simp only [defect,θ_plus,θ_opp,θ_mult,θ_times,θ_shift,map_mul,expand_C,euler]
  ring

/-- Substitute the universal branch at 0. The sign follows from
    preserving the constant term, not from a choice of square root. -/
theorem universal (g:Germ l m) (h₂:IsUnit (2:R)) :
    ∃ (σ:R⟦X⟧→ₐ[R]R⟦X⟧) (B:R⟦X⟧), σ X=g.u ∧ θ g=σ B*D g.u := by
  obtain ⟨r,hr⟩:=through l m h₂ (u:=X) constantCoeff_X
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

theorem θ_div (g:Germ l m) (h₂:IsUnit (2:R)) (p:R) (div:∀j:ℕ,(j+1:R)∣p^j)
    (hu:C p∣g.u) (n:ℕ) : p*n∣coeff n (θ g) :=by
  obtain ⟨σ,B,hσ,hθ⟩:=g.universal h₂
  rw [hθ]
  simpa only [pow_zero,mul_one] using primitive_div p div σ hσ hu g.base n (n+1) B 0 (by omega)


#print axioms θ_plus
#print axioms θ_defect
#print axioms universal
#print axioms θ_div
end DotsLift.CrossPrime.Triad.Jacobi.Germ
end
