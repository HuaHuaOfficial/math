import ReciprocalSums.Arithmetic.TransferLink
import ReciprocalSums.Arithmetic.Torsion
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.GroupTheory.Torsion

/-!
# Geometric finiteness on the actual local Legendre curve

No model reduction or good prime is needed. In a bounded primary
subgroup both chords through two nearby abscissae are bounded. Their
difference forces y to approach zero; bounded duplication forces
x²-m to approach zero as well. The two limits are incompatible.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves WeierstrassCurve Filter IsUltrametricDist AddCommGroup
open scoped Classical Topology

variable {K:Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {m x y t z:K} {e:ℕ}

def radius (m:K) := max 1 ‖m‖
omit [CharZero K] [IsUltrametricDist K] in
theorem radius_one (m:K) : 1≤radius m:=le_max_left ..
omit [CharZero K] [IsUltrametricDist K] in
theorem radius_val (m:K) : ‖m‖≤radius m:=le_max_right ..

omit [CharZero K] in
theorem outside (h:‖t‖<‖x‖) : ‖x-t‖=‖x‖ := by
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg];exact h.ne'),
    norm_neg,max_eq_left h.le]

theorem big (h:(E m).Nonsingular x y) (hx:radius m<‖x‖) :
    y≠(E m).negY x y ∧ ‖x‖≤‖(E m).addX x x ((E m).slope x x y y)‖ := by
  have h₀:=(radius_one m).trans_lt hx
  have hu:=(radius_val m).trans_lt hx
  have h₁:‖(1:K)‖<‖x‖:=by rwa [norm_one]
  have hs:‖m‖<‖x^2‖:=by rw [norm_pow];nlinarith
  have hy:‖y‖^2=‖x‖*‖x‖*‖x‖:=by
    rw [←norm_pow,equation.mp h.1,norm_mul,norm_mul,outside h₁,outside hu]
  have hpos:0<‖x‖:=by linarith
  have hz:y≠(E m).negY x y:=by
    rw [neg_y]
    intro he
    have e:y=0:=by linear_combination he/2
    rw [e,norm_zero,zero_pow (by norm_num)] at hy
    exact (show 0<‖x‖*‖x‖*‖x‖ by positivity).ne hy
  refine ⟨hz,?_⟩
  have h₂:‖(2:K)‖≤1:=by
    simpa only [one_add_one_eq_two,norm_one,max_self] using norm_add_le_max (1:K) 1
  have hn:y≠0:=by intro e;apply hz;rw [neg_y,e,neg_zero]
  have hp2:0<‖(2:K)‖:=norm_pos_iff.mpr (by norm_num)
  rw [ReciprocalSums.Transfer.old_duplicate h hz,norm_div,norm_pow,norm_pow,outside hs,
    norm_pow,norm_mul,mul_pow,hy,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖x‖*(1^2*(‖x‖*‖x‖*‖x‖)) := by gcongr
    _ = _ := by ring

theorem bound (h:(E m).Nonsingular x y)
    (he:Affine.Point.some x y h∈primaryComponent (Points m) 2) : ‖x‖≤radius m := by
  obtain ⟨e,hp⟩:=he
  induction e generalizing x y with
  | zero =>
    rw [pow_zero,one_smul] at hp
    exact False.elim (Affine.Point.some_ne_zero _ hp)
  | succ e ih =>
    by_contra! hx
    obtain ⟨hu,ha⟩:=big h hx
    rw [pow_succ,mul_smul,two_smul,Affine.Point.add_self_of_Y_ne hu] at hp
    exact (ha.trans (ih _ hp)).not_gt hx

theorem slope_bound (h:(E m).Nonsingular x y) (j:(E m).Nonsingular t z)
    (he:Affine.Point.some x y h∈primaryComponent (Points m) 2)
    (hf:Affine.Point.some t z j∈primaryComponent (Points m) 2)
    (hx:x≠t) :
    ‖y-z‖^2≤radius m*‖x-t‖^2 := by
  have hk:=(primaryComponent (Points m) 2).add_mem he hf
  rw [Affine.Point.add_of_X_ne hx] at hk
  have ha:=bound _ hk
  let L:=(E m).slope x t y z
  have hz:(E m).addX x t L=L^2+(1+m)-x-t:=by simp only [Affine.addX,E];ring
  have hsum {a b:K} (u:‖a‖≤radius m) (v:‖b‖≤radius m) :
      ‖a+b‖≤radius m:= (norm_add_le_max a b).trans (max_le u v)
  have hm:=hsum (show ‖(1:K)‖≤radius m by rw [norm_one];exact radius_one _) (radius_val m)
  have hs:‖L^2‖≤radius m:=by
    rw [show L^2=(E m).addX x t L+x+t+ -(1+m) by rw [hz];ring]
    exact hsum (hsum (hsum ha (bound h he)) (bound j hf)) (by rwa [norm_neg])
  rw [norm_pow,show L=(y-z)/(x-t) by exact Affine.slope_of_X_ne hx,
    norm_div,div_pow,div_le_iff₀ (by exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _)] at hs
  exact hs

def coords (m:K) : Set K := {x | ∃y:K,∃h:(E m).Nonsingular x y,
  y≠0 ∧ Affine.Point.some x y h∈primaryComponent (Points m) 2}

theorem apart (h₂:‖(2:K)‖=1) (he:x∈coords m) (hf:t∈coords m) (hx:x≠t) :
    ‖x*(x-1)*(x-m)‖≤radius m*‖x-t‖^2 ∧
    ‖(x^2-m)^2‖≤radius m*(radius m*‖x-t‖^2) := by
  obtain ⟨y,h,hy,hp⟩:=he
  obtain ⟨z,j,_,hq⟩:=hf
  have ha:=slope_bound h j hp hq hx
  have hj:=(primaryComponent (Points m) 2).neg_mem hq
  rw [Affine.Point.neg_some] at hj
  have hb:=slope_bound h _ hp hj hx
  rw [neg_y] at hb
  have hc:‖y‖^2≤radius m*‖x-t‖^2:=by
    have hnorm:=norm_add_le_max (y-z) (y- -z)
    rw [show y-z+(y- -z)=2*y by ring,norm_mul,h₂,one_mul] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
      rcases le_total ‖y-z‖ ‖y- -z‖ with a|a
      · rwa [max_eq_right a]
      rwa [max_eq_left a])
  refine ⟨by rwa [←equation.mp h.1,norm_pow],?_⟩
  have hny:y≠(E m).negY x y:=by rw [neg_y];intro a;apply hy;linear_combination a/2
  have hd:=(primaryComponent (Points m) 2).add_mem hp hp
  rw [Affine.Point.add_self_of_Y_ne hny] at hd
  have hu:=bound _ hd
  rw [ReciprocalSums.Transfer.old_duplicate h hny,norm_div,norm_pow (2*y),norm_mul,h₂,one_mul,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr hy) _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hc (le_trans zero_le_one (radius_one _)))

variable [ProperSpace K]

theorem finite (hm:m≠0) (hl:m≠1) (h₂:‖(2:K)‖=1) : (coords m).Finite := by
  by_contra hi
  let a:=Set.Infinite.natEmbedding (coords m) hi
  let b:ℕ→K:=fun i=>(a i).val
  have h:∀i,b i∈coords m:=fun i=>(a i).property
  have hmemb:∀i,b i∈Metric.closedBall (0:K) (radius m):=by
    intro i
    obtain ⟨y,hy,_,he⟩:=h i
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bound hy he
  obtain ⟨u,_,f,hf,hu⟩:=(isCompact_closedBall (0:K) (radius m)).tendsto_subseq hmemb
  let c:ℕ→K:=b ∘ f
  have hc:Tendsto c atTop (𝓝 u):=hu
  have hd:Tendsto (fun i=>c (i+1)) atTop (𝓝 u):=hc.comp (tendsto_add_atTop_nat 1)
  have hep:Tendsto (fun i=>radius m*‖c i-c (i+1)‖^2) atTop (𝓝 (0:ℝ)):=by
    simpa only [sub_self,norm_zero,zero_pow (by decide:2≠0),mul_zero] using
      (tendsto_const_nhds (x:=radius m)).mul ((hc.sub hd).norm.pow 2)
  have hk (i:ℕ):c i≠c (i+1):=
    fun h=>Nat.ne_of_lt (Nat.lt_succ_self i) (hf.injective (a.injective (Subtype.ext h)))
  have cap (i:ℕ):=apart h₂ (h (f i)) (h (f (i+1))) (hk i)
  have hp:=le_of_tendsto_of_tendsto
    (((hc.mul (hc.sub (tendsto_const_nhds (x:=(1:K))))).mul
      (hc.sub (tendsto_const_nhds (x:=m)))).norm) hep (Eventually.of_forall fun i=>(cap i).1)
  have hq:=le_of_tendsto_of_tendsto
    (((hc.pow 2).sub (tendsto_const_nhds (x:=m))).pow 2).norm
    ((tendsto_const_nhds (x:=radius m)).mul hep) (Eventually.of_forall fun i=>(cap i).2)
  rw [mul_zero] at hq
  have e₁:=norm_le_zero_iff.mp hp
  have e₂:=norm_le_zero_iff.mp hq
  have hs:u^2=m:=sub_eq_zero.mp (sq_eq_zero_iff.mp e₂)
  simp only [mul_eq_zero,sub_eq_zero] at e₁
  rcases e₁ with (e|e)|e
  · exact hm (by rw [←hs,e];norm_num)
  · exact hl (by rw [←hs,e];norm_num)
  rw [e] at hs
  exact (mul_ne_zero hm (sub_ne_zero.mpr hl)) (by linear_combination hs)

theorem bounded (hm:m≠0) (hl:m≠1) (h₂:‖(2:K)‖=1) :
    ∃a:ℕ,∀P∈primaryComponent (Points m) 2,(2:ℕ)^a • P=0 := by
  have hit (X:coords m) : ∃e:ℕ,∀y:K,∀h:(E m).Nonsingular X.val y,
      (2:ℕ)^e • Affine.Point.some X.val y h=0 := by
    obtain ⟨v,hv,_,a,ha⟩:=X.property
    refine ⟨a,?_⟩
    intro y h
    have hs:y^2=v^2:=(equation.mp h.1).trans (equation.mp hv.1).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl|rfl
    · exact ha
    have hx:Affine.Point.some X.val (-v) h= -Affine.Point.some X.val v hv:=by
      rw [Affine.Point.neg_some,Affine.Point.some.injEq]
      exact ⟨rfl,by rw [neg_y]⟩
    rw [hx,smul_neg,ha,neg_zero]
  choose e he using hit
  let _ := (finite hm hl h₂).fintype
  let a:ℕ:=1+Finset.univ.sup e
  refine ⟨a,?_⟩
  rintro (_|⟨x,y,h⟩) hp
  · exact smul_zero _
  by_cases hy:y=0
  · have hz:y=(E m).negY x y:=by rw [neg_y,hy,neg_zero]
    change (2:ℕ)^(1+Finset.univ.sup e) • _=0
    rw [pow_add,mul_comm,mul_smul,pow_one,two_smul,Affine.Point.add_self_of_Y_eq hz,smul_zero]
  let X:coords m:=⟨x,y,h,hy,hp⟩
  have hle:e X≤a:=(Finset.le_sup (f:=e) (Finset.mem_univ X)).trans (Nat.le_add_left ..)
  obtain ⟨w,hw⟩:=Nat.exists_eq_add_of_le hle
  rw [hw,pow_add,mul_comm,mul_smul,he X y h,smul_zero]

end ReciprocalSums.DescentCohomology.OddBound
end
