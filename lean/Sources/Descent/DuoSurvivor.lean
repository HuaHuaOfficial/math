import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-! In a mixed-characteristic ultrametric field, bounded positive
power sums force all the individual terms to be integral.  Elimination
by translations lets repeated terms retain their actual multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology
open Filter Function IsUltrametricDist Polynomial Finset
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
  {r:ℕ} [hr:Fact r.Prime] {I:Type} [Fintype I]

private theorem minus_le (u v:F) : ‖u-v‖≤max ‖u‖ ‖v‖:=by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max u (-v)

private theorem weighted (x:I→F) (h:∀k:ℕ,0<k→‖∑i,x i^k‖≤1) (s:Finset I) :
    ∃b:ℝ,∀k:ℕ,0<k→‖∑i,x i^k*∏j∈s,(x i-x j)‖≤b:=by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa only [prod_empty,mul_one] using h⟩
  | @insert j s hj ih =>
    obtain ⟨b,hb⟩:=ih
    refine ⟨max b (‖x j‖*b),fun k hk=>?_⟩
    have he:(∑i,x i^k * ∏t∈insert j s,(x i-x t))=
        (∑i,x i^(k+1)*∏t∈s,(x i-x t))-x j*(∑i,x i^k*∏t∈s,(x i-x t)):=by
      rw [mul_sum,←sum_sub_distrib]
      refine sum_congr rfl fun i _=>?_
      rw [prod_insert hj,pow_succ]
      ring
    rw [he]
    refine (minus_le _ _).trans (max_le_max (hb _ (Nat.succ_pos _)) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hk) (norm_nonneg _)

theorem bounded_terms (x:I→F) (h:∀k:ℕ,0<k→‖∑i,x i^k‖≤1) (t:I) :
    ‖x t‖≤1:=by
  let s:=univ.filter (fun j=>x t≠x j)
  let T:=univ.filter (fun j=>x t=x j)
  let c:=(T.card:F)*∏j∈s,(x t-x j)
  have hc:c≠0:=by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      (show T.Nonempty from ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).ne') ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi=>sub_ne_zero.mpr (mem_filter.mp hi).2
  obtain ⟨b,hb⟩:=weighted x h s
  have he(k:ℕ):(∑i,x i^k*∏j∈s,(x i-x j))=c*x t^k:=by
    rw [←Finset.sum_subset (f:=fun i=>x i^k*∏j∈s,(x i-x j)) (show T⊆univ from subset_univ _) (by
      intro i _ hi
      have his:i∈s:=by simpa [s,T] using hi
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero his (sub_self _)))]
    rw [Finset.sum_congr rfl (show ∀i∈T,x i^k*∏j∈s,(x i-x j)=x t^k*∏j∈s,(x t-x j) from
      fun i hi=>by rw [←(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul]
    unfold c
    ring
  by_contra! hl
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (b/‖c‖) hl
  have hp:=hb (k+1) (by omega)
  rw [he,norm_mul,mul_comm] at hp
  apply (not_lt.mpr hp)
  rw [norm_pow,←div_lt_iff₀ (norm_pos_iff.mpr hc)]
  exact hk.trans_le (pow_le_pow_right₀ hl.le (by omega))

def read (p:ℤ[X]) (z:F):F:=p.eval₂ (algebraMap ℤ F) z

theorem read_bound (p:ℤ[X]) {z:F} (hz:‖z‖≤1) : ‖read p z‖≤1:=by
  unfold read
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add]
    exact (norm_add_le_max _ _).trans (max_le hp hq)
  | monomial i a =>
    rw [eval₂_monomial,norm_mul,show algebraMap ℤ F a=(a:F) by simp,norm_pow]
    exact mul_le_one₀ (norm_intCast_le_one _ _) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hz)

theorem read_lip (p:ℤ[X]) {x y:F} (hx:‖x‖≤1) (hy:‖y‖≤1) :
    ‖read p x-read p y‖≤‖x-y‖:=by
  have hp(i:ℕ):‖x^i-y^i‖≤‖x-y‖:=by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x^(i+1)-y^(i+1)=x^i*(x-y)+(x^i-y^i)*y by ring]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih
  unfold read
  induction p using Polynomial.induction_on' with
  | add p q hq hr =>
    rw [eval₂_add,eval₂_add,add_sub_add_comm]
    exact (norm_add_le_max _ _).trans (max_le hq hr)
  | monomial i a =>
    rw [eval₂_monomial,eval₂_monomial,←mul_sub,norm_mul,show algebraMap ℤ F a=(a:F) by simp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one _ _)).trans (hp _)

#print axioms bounded_terms
#print axioms read_bound
#print axioms read_lip
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! A uniform contraction on each residue disc.  The approximating
polynomials can have unbounded degree and neither coefficient array
has to converge.  Only their values enter the limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology
open Filter Function IsUltrametricDist Polynomial Finset
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
  {r:ℕ} [hr:Fact r.Prime] {I:Type} [Fintype I]

def slope (x y:F):ℕ→F
  | 0 => 0
  | n+1 => x^n+y*slope x y n

theorem slope_eq (x y:F) (n:ℕ):
    x^n-y^n=(x-y)*slope x y n:=by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope,mul_add,mul_left_comm (x-y) y,←ih]
    ring

theorem slope_self (x:F) (n:ℕ):
    slope x x (n+1)=((n+1:ℕ):F)*x^n:=by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope,ih]
    push_cast
    ring

theorem slope_lip {x y:F} (hx:‖x‖≤1) (hy:‖y‖≤1) (n:ℕ):
    ‖slope x y n-slope y y n‖≤‖x-y‖:=by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope,slope,add_sub_add_comm,←mul_sub]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simpa only [read,eval₂_pow,eval₂_X] using read_lip (X^n) hx hy
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih

theorem slope_small {x y:F} (hx:‖x‖≤1) (hy:‖y‖≤1)
    (hr':‖(r:F)‖<1) (h:‖x-y‖<1) : ‖slope x y r‖<1:=by
  have hu:‖slope y y r‖<1:=by
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hr.out.ne_zero
    change r=n+1 at hn
    rw [hn,slope_self,←hn,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans_lt hr'
  have ht:=norm_add_le_max (slope x y r-slope y y r) (slope y y r)
  rw [sub_add_cancel] at ht
  exact ht.trans_lt (max_lt ((slope_lip hx hy r).trans_lt h) hu)

def rescue (r:ℕ) (p q:ℤ[X]) (x:F):F:=
  x^r+(r:F)*(read p x/read q x)

def Spring (r:ℕ) (p q:ℕ→ℤ[X]) (x z:F):Prop:=
  ‖x‖≤1 ∧ (∀ᶠ k in atTop,‖read (q k) x‖=1) ∧
    Tendsto (fun k=>rescue r (p k) (q k) x) atTop (𝓝 z)

theorem ratio_lip (p q:ℤ[X]) {x y:F} (hx:‖x‖≤1) (hy:‖y‖≤1)
    (hu:‖read q x‖=1) (hv:‖read q y‖=1) :
    ‖read p x/read q x-read p y/read q y‖≤‖x-y‖:=by
  have ne:read q x≠0:=norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  have nf:read q y≠0:=norm_ne_zero_iff.mp (by rw [hv];exact one_ne_zero)
  rw [div_sub_div _ _ ne nf,norm_div,norm_mul (read q x) _,hu,hv,mul_one,div_one,
    show read p x*read q y-read q x*read p y=
      (read p x-read p y)*read q y+read p y*(read q y-read q x) by ring]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul,hv,mul_one]
    exact read_lip _ hx hy
  rw [norm_mul,norm_sub_rev (read q y)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (read_bound _ hy)).trans (read_lip _ hx hy)

variable {p q:ℕ→ℤ[X]} {x y z w:F}

theorem Spring.shrink (hx:Spring r p q x z) (hy:Spring r p q y w)
    (hr':‖(r:F)‖<1) (hd:‖x-y‖<1) :
    ‖z-w‖≤max ‖slope x y r‖ ‖(r:F)‖ * ‖x-y‖:=by
  refine le_of_tendsto (hx.2.2.sub hy.2.2).norm ?_
  filter_upwards [hx.2.1,hy.2.1] with k hk hl
  simp only [rescue,add_sub_add_comm,←mul_sub,slope_eq x y r]
  refine (norm_add_le_max _ _).trans ?_
  rw [norm_mul,mul_comm ‖x-y‖,norm_mul,max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (ratio_lip _ _ hx.1 hy.1 hk hl) (norm_nonneg _))

theorem Spring.strict (hx:Spring r p q x z) (hy:Spring r p q y w)
    (hr':‖(r:F)‖<1) (hd:‖x-y‖<1) (hne:z≠w):
    ‖z-w‖<‖x-y‖:=by
  have h:=hx.shrink hy hr' hd
  have hp:0<‖x-y‖:=by
    by_contra! hb
    rw [le_antisymm hb (norm_nonneg _),mul_zero] at h
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).not_ge h
  exact h.trans_lt (mul_lt_of_lt_one_left hp (max_lt
    (slope_small hx.1 hy.1 hr' hd) hr'))

theorem spring_period {m:ℕ} (hm:0<m) (hr':‖(r:F)‖<1) (x y:ℕ→F)
    (hx:∀i<m,Spring r p q (x i) (x (i+1))) (hy:∀i<m,Spring r p q (y i) (y (i+1)))
    (hc:∀i<m,‖x i-y i‖<1) (hp:x m=x 0) (hq:y m=y 0):x 0=y 0:=by
  by_contra h
  have hb(i:ℕ)(hi:i≤m):‖x i-y i‖≤‖x 0-y 0‖:=by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      by_cases he:x (i+1)=y (i+1)
      · rw [he,sub_self,norm_zero]; exact norm_nonneg _
      exact ((hx i hi).strict (hy i hi) hr' (hc i hi) he).le.trans (ih (by omega))
  obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  change m=i+1 at hi
  have he:x (i+1)≠y (i+1):=by rwa [←hi,hp,hq]
  have hi':i<m:=by omega
  have ht:=((hx i hi').strict (hy i hi') hr' (hc i hi') he).trans_le (hb i hi'.le)
  rw [←hi,hp,hq] at ht
  exact ht.false

#print axioms slope_small
#print axioms ratio_lip
#print axioms spring_period
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! When one branch is a unit the weighted neighbor is its value,
even if one did not know *any* bound on the other j-values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology
open Filter Function IsUltrametricDist Polynomial Finset
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
  {r:ℕ} [hr:Fact r.Prime] {I:Type} [Fintype I]

variable {p q:ℕ→ℤ[X]} {x y:F}

theorem sole_limit (T Y:I→F) (t:I) (ht:‖T t‖=1)
    (h:∀j,j≠t→‖T j‖<1) :
    Tendsto (fun k:ℕ=>(∑i,T i^k*Y i)/T t^k) atTop (𝓝 (Y t)):=by
  have ne:T t≠0:=norm_ne_zero_iff.mp (by rw [ht];exact one_ne_zero)
  have he(i:I):Tendsto (fun k:ℕ=>(T i/T t)^k*Y i) atTop (𝓝 (if i=t then Y t else 0)):=by
    by_cases hh:i=t
    · subst i
      simp [div_self ne]
    have hs:‖T i/T t‖<1:=by rw [norm_div,ht,div_one];exact h i hh
    simpa [hh] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs).mul_const (Y i)
  have H:=tendsto_finsetSum (f:=fun i:I=>fun k:ℕ=>(T i/T t)^k*Y i)
    (a:=fun i=>if i=t then Y t else 0) univ (fun i _=>he i)
  simpa [div_pow, div_mul_eq_mul_div, show ∀(k:ℕ), (∑i,T i^k*Y i)/T t^k=∑i,T i^k*Y i/T t^k from fun k=>by simp only [div_eq_mul_inv, Finset.sum_mul]] using H

theorem close_unit {u:F} (hu:‖u-1‖<1):‖u‖=1:=by
  have h:=norm_add_le_max (u-1) (1:F)
  rw [sub_add_cancel,norm_one,max_eq_right hu.le] at h
  have h':=minus_le u (u-1)
  rw [sub_sub_cancel,norm_one,le_max_iff] at h'
  exact le_antisymm h (h'.resolve_right (not_le.mpr hu))

theorem sole (hx:‖x‖≤1) (T Y:I→F) (t:I) (ht:‖T t‖=1)
    (h:∀j,j≠t→‖T j‖<1)
    (hp:∀k:ℕ,0<k→(r:F)*read (p k) x=(∑i,T i^k*Y i)-x^r*(∑i,T i^k))
    (hq:∀k:ℕ,0<k→ read (q k) x=∑i,T i^k) :
    Spring r p q x (Y t):=by
  have ne:T t≠0:=norm_ne_zero_iff.mp (by rw [ht];exact one_ne_zero)
  have hv:Tendsto (fun k:ℕ=>(∑i,T i^k)/T t^k) atTop (𝓝 1):=by
    simpa only [mul_one] using sole_limit T (fun _=>1) t ht h
  have he:∀ᶠ k:ℕ in atTop,‖read (q k) x‖=1:=by
    filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hv 1 one_pos] with k hk h1
    rw [dist_eq_norm] at h1
    rw [hq k hk]
    simpa only [norm_div,norm_pow,ht,one_pow,div_one] using close_unit h1
  refine ⟨hx,he,?_⟩
  have hh:=((sole_limit T Y t ht h).div hv one_ne_zero)
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [he,eventually_gt_atTop 0] with k hu hk
  have h0:read (q k) x≠0:=norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  change ((∑i,T i^k*Y i)/T t^k)/((∑i,T i^k)/T t^k)=_
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ ne),←hq k hk,rescue,←mul_div_assoc,
    hp k hk,←hq k hk,sub_div,mul_div_cancel_right₀ _ h0]
  abel

theorem Spring.close (hx:Spring r p q x y) : ‖y-x^r‖≤‖(r:F)‖:=by
  refine le_of_tendsto (hx.2.2.sub_const (x^r)).norm ?_
  filter_upwards [hx.2.1] with k hq
  simp only [rescue,add_sub_cancel_left,norm_mul,norm_div,hq,div_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (read_bound _ hx.1)

theorem map_read {B:Type} [Field B] (i:F→+*B) (P:ℤ[X]) (z:F):
    i (read P z)=P.eval₂ (algebraMap ℤ B) (i z):=by
  unfold read
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>rw [eval₂_add,map_add,hp,hq,eval₂_add]
  | monomial n a =>simp [eval₂_monomial]

variable {B:Type} [NormedField B] [IsUltrametricDist B] [CharZero B]

theorem spring_map (i:F→+*B) (hi:∀a,‖i a‖=‖a‖) :
    Spring r p q (i x) (i y) ↔ Spring r p q x y:=by
  have he(k:ℕ):rescue r (p k) (q k) (i x)=i (rescue r (p k) (q k) x):=by
    simp only [rescue,map_add,map_mul,map_natCast,map_div₀,map_pow,map_read] <;> rfl
  have hn(k:ℕ): ‖read (q k) (i x)‖=‖read (q k) x‖:=by
    rw [←hi (read (q k) x),map_read];rfl
  simp only [Spring,hi,hn,he,Metric.tendsto_nhds,dist_eq_norm,←map_sub]

theorem Spring.orbit (hx:Spring r p q x y) (f:F→+*F) (hf:∀z,‖f z‖=‖z‖) :
    Spring r p q (f x) (f y):=(spring_map f hf).mpr hx

#print axioms sole
#print axioms Spring.close
#print axioms spring_map
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end
