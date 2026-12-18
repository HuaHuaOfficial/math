import DotsCrossGOddPrice

/-! A compact bound at every odd place for the actual split cubic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsLift.CrossPrime.Triad.OddBound
open WeierstrassCurve Filter IsUltrametricDist AddCommGroup
open DotsCT.OddBound (outside)
open scoped Classical Topology
variable {K:Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {α β x y t z:K} {e:ℕ}

def radius (α β:K) := max 1 (max ‖α‖ ‖β‖)
omit [CharZero K] [IsUltrametricDist K] in
theorem radius_one (α β:K) : 1≤radius α β:=le_max_left ..
omit [CharZero K] [IsUltrametricDist K] in
theorem radius_left (α β:K) : ‖α‖≤radius α β:=(le_max_left ‖α‖ ‖β‖).trans (le_max_right ..)
omit [CharZero K] [IsUltrametricDist K] in
theorem radius_right (α β:K) : ‖β‖≤radius α β:=(le_max_right ‖α‖ ‖β‖).trans (le_max_right ..)

omit [IsUltrametricDist K] in
theorem duplicate (h : (E α β).Nonsingular x y) (he : y ≠ (E α β).negY x y) :
    (E α β).addX x x ((E α β).slope x x y y) = (x^2-α*β)^2/(2*y)^2 := by
  rw [Affine.addX_self_of_Y_ne h.1 he,Affine.den_duplication_eq h.1]
  simp only [E,b₄,b₆,b₈]
  ring

theorem big (h:(E α β).Nonsingular x y) (hx:radius α β<‖x‖) :
    y≠(E α β).negY x y ∧ ‖x‖≤‖(E α β).addX x x ((E α β).slope x x y y)‖ := by
  have h₀:=(radius_one α β).trans_lt hx
  have hu:=(radius_right α β).trans_lt hx
  have h₁:=(radius_left α β).trans_lt hx
  have hs:‖α*β‖<‖x^2‖:=by
    rw [norm_pow,norm_mul,pow_two]
    exact (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hu (by linarith))
  have hy:‖y‖^2=‖x‖*‖x‖*‖x‖:=by
    rw [←norm_pow,equation.mp h.1,norm_mul,norm_mul,outside h₁,outside hu]
  have hpos:0<‖x‖:=by linarith
  have hz:y≠(E α β).negY x y:=by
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
  rw [duplicate h hz,norm_div,norm_pow,norm_pow,outside hs,
    norm_pow,norm_mul,mul_pow,hy,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖x‖*(1^2*(‖x‖*‖x‖*‖x‖)) := by gcongr
    _ = _ := by ring

theorem bound (h:(E α β).Nonsingular x y)
    (he:Affine.Point.some x y h∈primaryComponent (Points α β) 2) : ‖x‖≤radius α β := by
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

theorem slope_bound (h:(E α β).Nonsingular x y) (j:(E α β).Nonsingular t z)
    (he:Affine.Point.some x y h∈primaryComponent (Points α β) 2)
    (hf:Affine.Point.some t z j∈primaryComponent (Points α β) 2)
    (hx:x≠t) :
    ‖y-z‖^2≤radius α β*‖x-t‖^2 := by
  have hk:=(primaryComponent (Points α β) 2).add_mem he hf
  rw [Affine.Point.add_of_X_ne hx] at hk
  have ha:=bound _ hk
  let L:=(E α β).slope x t y z
  have hz:(E α β).addX x t L=L^2+(α+β)-x-t:=by simp only [Affine.addX,E];ring
  have hsum {a b:K} (u:‖a‖≤radius α β) (v:‖b‖≤radius α β) :
      ‖a+b‖≤radius α β:= (norm_add_le_max a b).trans (max_le u v)
  have hm:=hsum (radius_left α β) (radius_right α β)
  have hs:‖L^2‖≤radius α β:=by
    rw [show L^2=(E α β).addX x t L+x+t+ -(α+β) by rw [hz];ring]
    exact hsum (hsum (hsum ha (bound h he)) (bound j hf)) (by rwa [norm_neg])
  rw [norm_pow,show L=(y-z)/(x-t) by exact Affine.slope_of_X_ne hx,
    norm_div,div_pow,div_le_iff₀ (by exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _)] at hs
  exact hs

def coords (α β:K) : Set K := {x | ∃y:K,∃h:(E α β).Nonsingular x y,
  y≠0 ∧ Affine.Point.some x y h∈primaryComponent (Points α β) 2}

theorem apart (h₂:‖(2:K)‖=1) (he:x∈coords α β) (hf:t∈coords α β) (hx:x≠t) :
    ‖x*(x-α)*(x-β)‖≤radius α β*‖x-t‖^2 ∧
    ‖(x^2-α*β)^2‖≤radius α β*(radius α β*‖x-t‖^2) := by
  obtain ⟨y,h,hy,hp⟩:=he
  obtain ⟨z,j,_,hq⟩:=hf
  have ha:=slope_bound h j hp hq hx
  have hj:=(primaryComponent (Points α β) 2).neg_mem hq
  rw [Affine.Point.neg_some] at hj
  have hb:=slope_bound h _ hp hj hx
  rw [neg_y] at hb
  have hc:‖y‖^2≤radius α β*‖x-t‖^2:=by
    have hnorm:=norm_add_le_max (y-z) (y- -z)
    rw [show y-z+(y- -z)=2*y by ring,norm_mul,h₂,one_mul] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
      rcases le_total ‖y-z‖ ‖y- -z‖ with a|a
      · rwa [max_eq_right a]
      rwa [max_eq_left a])
  refine ⟨by rwa [←equation.mp h.1,norm_pow],?_⟩
  have hny:y≠(E α β).negY x y:=by rw [neg_y];intro a;apply hy;linear_combination a/2
  have hd:=(primaryComponent (Points α β) 2).add_mem hp hp
  rw [Affine.Point.add_self_of_Y_ne hny] at hd
  have hu:=bound _ hd
  rw [duplicate h hny,norm_div,norm_pow (2*y),norm_mul,h₂,one_mul,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr hy) _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hc (le_trans zero_le_one (radius_one _ _)))

variable [ProperSpace K]

theorem finite (hα:α≠0) (hm:β≠0) (hl:α≠β) (h₂:‖(2:K)‖=1) : (coords α β).Finite := by
  by_contra hi
  let a:=Set.Infinite.natEmbedding (coords α β) hi
  let b:ℕ→K:=fun i=>(a i).val
  have h:∀i,b i∈coords α β:=fun i=>(a i).property
  have hmemb:∀i,b i∈Metric.closedBall (0:K) (radius α β):=by
    intro i
    obtain ⟨y,hy,_,he⟩:=h i
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bound hy he
  obtain ⟨u,_,f,hf,hu⟩:=(isCompact_closedBall (0:K) (radius α β)).tendsto_subseq hmemb
  let c:ℕ→K:=b ∘ f
  have hc:Tendsto c atTop (𝓝 u):=hu
  have hd:Tendsto (fun i=>c (i+1)) atTop (𝓝 u):=hc.comp (tendsto_add_atTop_nat 1)
  have hep:Tendsto (fun i=>radius α β*‖c i-c (i+1)‖^2) atTop (𝓝 (0:ℝ)):=by
    simpa only [sub_self,norm_zero,zero_pow (by decide:2≠0),mul_zero] using
      (tendsto_const_nhds (x:=radius α β)).mul ((hc.sub hd).norm.pow 2)
  have hk (i:ℕ):c i≠c (i+1):=
    fun h=>Nat.ne_of_lt (Nat.lt_succ_self i) (hf.injective (a.injective (Subtype.ext h)))
  have cap (i:ℕ):=apart h₂ (h (f i)) (h (f (i+1))) (hk i)
  have hp:=le_of_tendsto_of_tendsto
    (((hc.mul (hc.sub (tendsto_const_nhds (x:=α)))).mul
      (hc.sub (tendsto_const_nhds (x:=β)))).norm) hep (Eventually.of_forall fun i=>(cap i).1)
  have hq:=le_of_tendsto_of_tendsto
    (((hc.pow 2).sub (tendsto_const_nhds (x:=α*β))).pow 2).norm
    ((tendsto_const_nhds (x:=radius α β)).mul hep) (Eventually.of_forall fun i=>(cap i).2)
  rw [mul_zero] at hq
  have e₁:=norm_le_zero_iff.mp hp
  have e₂:=norm_le_zero_iff.mp hq
  have hs:u^2=α*β:=sub_eq_zero.mp (sq_eq_zero_iff.mp e₂)
  simp only [mul_eq_zero,sub_eq_zero] at e₁
  rcases e₁ with (e|e)|e
  · exact (mul_ne_zero hα hm) (by rw [←hs,e]; norm_num)
  · rw [e] at hs
    exact (mul_ne_zero hα (sub_ne_zero.mpr hl)) (by linear_combination hs)
  rw [e] at hs
  exact (mul_ne_zero hm (sub_ne_zero.mpr hl.symm)) (by linear_combination hs)

theorem bounded (hα:α≠0) (hm:β≠0) (hl:α≠β) (h₂:‖(2:K)‖=1) :
    ∃a:ℕ,∀P∈primaryComponent (Points α β) 2,(2:ℕ)^a • P=0 := by
  have hit (X:coords α β) : ∃e:ℕ,∀y:K,∀h:(E α β).Nonsingular X.val y,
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
  let _ := (finite hα hm hl h₂).fintype
  let a:ℕ:=1+Finset.univ.sup e
  refine ⟨a,?_⟩
  rintro (_|⟨x,y,h⟩) hp
  · exact smul_zero _
  by_cases hy:y=0
  · have hz:y=(E α β).negY x y:=by rw [neg_y,hy,neg_zero]
    change (2:ℕ)^(1+Finset.univ.sup e) • _=0
    rw [pow_add,mul_comm,mul_smul,pow_one,two_smul,Affine.Point.add_self_of_Y_eq hz,smul_zero]
  let X:coords α β:=⟨x,y,h,hy,hp⟩
  have hle:e X≤a:=(Finset.le_sup (f:=e) (Finset.mem_univ X)).trans (Nat.le_add_left ..)
  obtain ⟨w,hw⟩:=Nat.exists_eq_add_of_le hle
  rw [hw,pow_add,mul_comm,mul_smul,he X y h,smul_zero]

#print axioms big
#print axioms bound
#print axioms slope_bound
#print axioms apart
#print axioms finite
#print axioms bounded
end DotsLift.CrossPrime.Triad.OddBound
end
