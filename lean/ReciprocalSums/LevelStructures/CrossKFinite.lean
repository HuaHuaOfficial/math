import ReciprocalSums.LevelStructures.CrossKPeriod
import ReciprocalSums.DescentCohomology.CTFieldSum

/-! Finite trace transport.  Only after counting the actual three-root
model over the prime field do we use the geometric Legendre frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve Finset ZMod
open scoped Classical

variable {q : ℕ} [hq:Fact q.Prime]

def trace (u v:ZMod q) : ℤ := (q:ℤ)+1-Nat.card (Points u v)

def rawTrace (u v:ZMod q) : ℤ :=
  -(∑ x:ZMod q, quadraticChar (ZMod q) (x*(x-u)*(x-v)))

private def chart (u v:ZMod q) (hd:(E u v).Δ ≠ 0) :
    Points u v ≃ Option (Σ x:ZMod q,{y:ZMod q // y^2=x*(x-u)*(x-v)}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x,y,equation.mp
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mpr h)⟩
  invFun
    | none => .zero
    | some ⟨x,y,h⟩ => .some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
        (equation.mpr h))
  left_inv P := by cases P <;> rfl
  right_inv P := by rcases P with _|⟨x,y,h⟩ <;> rfl


theorem raw_eq (ho:q≠2) (u v:ZMod q) (hd:(E u v).Δ≠0) :
    rawTrace u v=trace u v := by
  have hs (x:ZMod q) :
      (Fintype.card {y:ZMod q // y^2=x*(x-u)*(x-v)} : ℤ)=
        quadraticChar (ZMod q) (x*(x-u)*(x-v))+1 := by
    have h:=quadraticChar_card_sqrts ((ringChar_zmod_n q).substr ho) (x*(x-u)*(x-v))
    rw [Set.toFinset_card] at h
    exact h
  unfold trace rawTrace
  rw [Nat.card_congr (chart _ _ hd),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma,
      Nat.cast_add,Nat.cast_sum]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  push_cast
  ring


theorem raw_reframe {u v:ZMod q} (hu:u≠0) :
    rawTrace u v = quadraticChar (ZMod q) u * rawTrace 1 (v/u) := by
  unfold rawTrace
  rw [mul_neg,Finset.mul_sum]
  congr 1
  have hs:=Equiv.sum_comp (Equiv.mulLeft₀ u hu)
    (fun x:ZMod q=>quadraticChar (ZMod q) (x*(x-u)*(x-v)))
  rw [←hs]
  refine Finset.sum_congr rfl fun x _=>?_
  change quadraticChar (ZMod q) (u*x*(u*x-u)*(u*x-v))=_
  rw [show u*x*(u*x-u)*(u*x-v)=u^3*(x*(x-1)*(x-v/u)) by field_simp,
    map_mul,map_pow]
  rcases quadraticChar_dichotomy hu with h|h <;> rw [h] <;> norm_num

theorem trace_reframe (ho:q≠2) {u v:ZMod q} (hd:(E u v).Δ≠0) :
    trace u v = quadraticChar (ZMod q) u *
      ((q:ℤ)+1-Nat.card (ReciprocalSums.EllipticCurves.Points (v/u))) := by
  have hu:u≠0:=by intro h;exact hd (by simp [discriminant,h])
  have hv:v≠0:=by intro h;exact hd (by simp [discriminant,h])
  have he:v/u≠1:=by
    intro h
    have h' := (div_eq_one_iff_eq hu).mp h
    exact hd (by simp [discriminant,h'])
  have hs:(E 1 (v/u)).Δ≠0:=by
    have h16:(16:ZMod q)≠0:=fun h=>hd (by rw [discriminant,h];ring)
    rw [discriminant]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ one_ne_zero))
       (pow_ne_zero _ (div_ne_zero hv hu))) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm he)))
  rw [←raw_eq ho _ _ hd,raw_reframe hu,raw_eq ho _ _ hs,trace,
      Nat.card_congr (Equiv.ofBijective _ (legAs_bijective (v/u)))]

theorem quadratic_power (u:ZMod q) :
    (quadraticChar (ZMod q) u:ZMod q)=u^(q/2) := by
  simpa only [legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val] using
    legendreSym.eq_pow q (u.val:ℤ)

theorem power_twist (ho:q≠2) {K:Type} [Field K] (i:ZMod q→+*K) {u:ZMod q} {t:K}
    (ht:t^2=i u) : t^q=(quadraticChar (ZMod q) u:K)*t := by
  have hq' : 2*(q/2)+1=q := by
    obtain ⟨n,hn⟩ := hq.out.odd_of_ne_two ho
    omega
  calc
    _ = t^(2*(q/2)+1) := congrArg (t^·) hq'.symm
    _ = _ := by rw [pow_succ,pow_mul,ht,←map_pow,←quadratic_power,map_intCast]

end ReciprocalSums.CrossPrime.Triad.Series
