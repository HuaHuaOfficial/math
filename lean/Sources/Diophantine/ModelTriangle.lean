import DotsModelSheet
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Int.GCD

/-! Red46. The second j coordinate has exactly the required cusp separation:
translate by gamma outside Gamma0(N) and its effective growth exponent
is d/e < N, with positive integers d*e=N from the first-column gcd.
This uses no assertion that a pair of j-values separates every CM point. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace DotsMod
open UpperHalfPlane Filter ModularForm EisensteinSeries CongruenceSubgroup
open scoped Topology MatrixGroups Classical Manifold

def move (a b : ℝ) (ha : 0 < a) (z : ℍ) : ℍ :=
  ⟨a*(z:ℂ)+b,by simpa [Complex.im_ofReal_mul] using mul_pos ha z.im_pos⟩

theorem move_im {a b : ℝ} (ha : 0 < a) (z : ℍ) : (move a b ha z).im = a*z.im := by
  change ((a:ℂ)*z+b).im = _
  simp

variable {N : ℕ}

def mulN (hN : 1 < N) (z : ℍ) : ℍ :=
  ⟨(N:ℂ)*z,by
    rw [←Complex.ofReal_natCast,Complex.im_ofReal_mul]
    exact mul_pos (by exact_mod_cast (show 0<N by omega)) z.im_pos⟩

def second (hN : 1 < N) (z : ℍ) := jv (mulN hN z)

private theorem mobius (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ • z : ℍ):ℂ) =
      ((γ 0 0:ℂ)*z + (γ 0 1:ℂ)) / ((γ 1 0:ℂ)*z + (γ 1 1:ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private theorem det (γ : SL(2,ℤ)) :
    γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  exact h

private def mat (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩

private theorem matrix_action (a b c d : ℤ) (h : a*d-b*c=1) (z : ℍ) :
    ((mat a b c d h • z : ℍ):ℂ) =
      ((a:ℂ)*z + b) / ((c:ℂ)*z + d) := mobius _ _

theorem mem_level {γ : SL(2,ℤ)} :
    γ ∈ Gamma0 N ↔ (N:ℤ) ∣ γ 1 0 := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem fixed_second (hN : 1 < N) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    second hN (γ • z) = second hN z := by
  obtain ⟨c,hc⟩ := mem_level.mp hγ
  have hs : γ 0 0 * γ 1 1 - ((N:ℤ)*γ 0 1)*c = 1 := by
    have h := det γ
    rw [hc] at h
    linear_combination h
  let δ := mat (γ 0 0) ((N:ℤ)*γ 0 1) c (γ 1 1) hs
  have he : mulN hN (γ • z) = δ • mulN hN z := by
    apply UpperHalfPlane.ext
    change (N:ℂ)*((γ • z : ℍ):ℂ) = ((mat _ _ _ _ hs • mulN hN z : ℍ):ℂ)
    rw [mobius,matrix_action,hc]
    change (N:ℂ)*_ = ((γ 0 0:ℂ)*((N:ℂ)*z)+_) / ((c:ℂ)*((N:ℂ)*z)+_)
    push_cast
    rw [←mul_div_assoc]
    congr 1 <;> ring
  exact (congrArg jv he).trans (jv_fixed δ _)

private theorem reduce_column {n a b c d : ℤ} (hn : 0<n) (det : a*d-b*c=1)
    (h : ¬ n ∣ c) :
    ∃ D e r A C u v : ℤ, 0 < D ∧ 1 < e ∧ D*e=n ∧ A*u+C*v=1 ∧
      A*D=n*a ∧ C*D=c ∧ A*r-v*e=n*b ∧ C*r+u*e=d := by
  let D : ℤ := Int.gcd (n*a) c
  obtain ⟨A,hA⟩ : D ∣ n*a := Int.gcd_dvd_left _ _
  obtain ⟨C,hC⟩ : D ∣ c := Int.gcd_dvd_right _ _
  let u := Int.gcdA (n*a) c
  let v := Int.gcdB (n*a) c
  have hD : D = (n*a)*u + c*v := Int.gcd_eq_gcd_ab _ _
  let e := A*d-C*(n*b)
  let r := u*(n*b)+v*d
  have he : D*e=n := by
    dsimp only [e]
    linear_combination n*det - d*hA + n*b*hC
  have h0 : 0<D := by
    have h1 : 0 ≤ D := Int.natCast_nonneg _
    have h2 : D ≠ 0 := by
      intro heq
      rw [heq,zero_mul] at he
      exact hn.ne he
    omega
  have he0 : 0 < e := pos_of_mul_pos_right (he.symm ▸ hn) h0.le
  have he1 : 1 < e := by
    have h1 : e ≠ 1 := by
      intro hc
      rw [hc,mul_one] at he
      exact h ⟨C,by rw [←he]; exact hC⟩
    omega
  have hu : A*u+C*v=1 := by
    apply mul_left_cancel₀ h0.ne'
    linear_combination - hD + (-u)*hA + (-v)*hC
  refine ⟨D,e,r,A,C,u,v,h0,he1,he,hu,by rw [hA,mul_comm],by rw [hC,mul_comm],?_,?_⟩
  · dsimp only [e,r]
    linear_combination n*b*hu
  · dsimp only [e,r]
    linear_combination d*hu

theorem triangular (hN : 1 < N) (γ : SL(2,ℤ)) (hγ : γ ∉ Gamma0 N) :
    ∃ a b : ℝ, ∃ ha : 0<a, a<N ∧ ∀ z, second hN (γ • z) = jv (move a b ha z) := by
  obtain ⟨D,e,r,A,C,u,v,hD,he,hNe,hu,hA,hC,hB,hF⟩ :=
    reduce_column (n:=(N:ℤ)) (by omega) (det γ) (mt mem_level.mpr hγ)
  have he0 : (0:ℝ)<e := by exact_mod_cast (show 0<e by omega)
  have ha : 0 < (D:ℝ)/e := div_pos (by exact_mod_cast hD) he0
  have han : (D:ℝ)/e < N := by
    rw [div_lt_iff₀ he0]
    have hde : D < (N:ℤ)*e := by
      have hpos : 0 < D*e := by rw [hNe]; omega
      rw [←hNe]
      exact lt_trans (lt_mul_of_one_lt_right hD he)
        (lt_mul_of_one_lt_right hpos he)
    exact_mod_cast hde
  refine ⟨(D:ℝ)/e,(r:ℝ)/e,ha,han,fun z => ?_⟩
  have hs : A*u-(-v)*C=1 := by linear_combination hu
  let δ := mat A (-v) C u hs
  have hei : (e:ℂ) ≠ 0 := by exact_mod_cast (show e ≠0 by omega)
  have hm : (((move ((D:ℝ)/e) ((r:ℝ)/e) ha z):ℍ):ℂ) = ((D:ℂ)*z+r)/e := by
    change (((D:ℝ)/e:ℝ):ℂ)*z+(((r:ℝ)/e:ℝ):ℂ)=_
    push_cast
    ring
  have heq : mulN hN (γ • z) = δ • move ((D:ℝ)/e) ((r:ℝ)/e) ha z := by
    apply UpperHalfPlane.ext
    change (N:ℂ)*((γ • z : ℍ):ℂ) = ((mat _ _ _ _ hs • move _ _ ha z : ℍ):ℂ)
    rw [mobius,matrix_action,hm]
    have h1 : (A:ℂ)*(((D:ℂ)*z+r)/e)+((-v:ℤ):ℂ) =
        ((N:ℂ)*((γ 0 0:ℂ)*z+γ 0 1))/e := by
      have hx : (A:ℂ)*D=N*γ 0 0 := by exact_mod_cast hA
      have hy : (A:ℂ)*r-v*e=N*γ 0 1 := by exact_mod_cast hB
      push_cast
      field_simp
      linear_combination z*hx+hy
    have h2 : (C:ℂ)*(((D:ℂ)*z+r)/e)+u = ((γ 1 0:ℂ)*z+γ 1 1)/e := by
      have hx : (C:ℂ)*D=γ 1 0 := by exact_mod_cast hC
      have hy : (C:ℂ)*r+u*e=γ 1 1 := by exact_mod_cast hF
      field_simp
      linear_combination z*hx+hy
    rw [h1,h2,div_div_div_cancel_right₀ hei,mul_div_assoc]
  exact (congrArg jv heq).trans (jv_fixed δ _)

local notation "Δ" => ModularForm.discriminant
def qq (z : ℍ) := Function.Periodic.qParam 1 z
theorem qq_ne (z : ℍ) : qq z ≠ 0 := Function.Periodic.qParam_ne_zero _

theorem dlim : Tendsto (fun z => Δ z / qq z) atImInfty (𝓝 1) := by
  apply tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr
  intro z
  rw [discriminant_eq_q_prod,show Function.Periodic.qParam 1 ↑z = qq z from rfl,
    mul_div_cancel_left₀ _ (qq_ne z)]

theorem jlim : Tendsto (fun z => qq z * jv z) atImInfty (𝓝 1) := by
  have he : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hl := (he.pow 3).div dlim one_ne_zero
  rw [one_pow,div_one] at hl
  apply hl.congr
  intro z
  rw [Pi.div_apply,jv,div_div_eq_mul_div,mul_comm _ (qq z),mul_div_assoc]

theorem move_top {a b : ℝ} (ha : 0<a) :
    Tendsto (move a b ha) atImInfty atImInfty := by
  rw [atImInfty,tendsto_comap_iff]
  simp only [Function.comp_def,move_im]
  exact (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_comap

theorem rate {a b : ℝ} (ha : 0<a) (hn : a < N) :
    Tendsto (fun z => qq z ^ N / qq (move a b ha z)) atImInfty (𝓝 0) := by
  let c := -2 * Real.pi * ((N:ℝ)-a)
  have hc : c < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hn)
  have ht : Tendsto (fun z : ℍ => c*z.im) atImInfty atBot :=
    (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap).const_mul_atTop_of_neg hc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (Real.tendsto_exp_atBot.comp ht).congr
  intro z
  simp only [Function.comp_apply,qq,norm_div,norm_pow,Function.Periodic.norm_qParam,
    div_one,←Real.exp_nat_mul,←Real.exp_sub,coe_im,move_im]
  congr 1
  dsimp only [c]
  ring

theorem move_jlim {a b : ℝ} (ha : 0<a) (hn : a < N) :
    Tendsto (fun z => qq z ^ N * jv (move a b ha z)) atImInfty (𝓝 0) := by
  have h := (rate (b:=b) ha hn).mul (jlim.comp (move_top (b:=b) ha))
  rw [zero_mul] at h
  apply h.congr
  intro z
  simp only [Function.comp_apply,←mul_assoc,div_mul_cancel₀ _ (qq_ne _)]

theorem regular_move {a b : ℝ} (ha : 0<a) :
    Regular (fun z => jv (move a b ha z)) := by
  have hh (z : ℍ) : A (fun z => jv (move a b ha z)) z := by
    have h : AnalyticAt ℂ (jv ∘ ofComplex) (((a:ℂ)*(z:ℂ))+b) :=
      a_of_diff jv_holo (move a b ha z)
    have he := h.comp (f:=fun w : ℂ => (a:ℂ)*w+b) (x:=(z:ℂ)) (by fun_prop)
    apply he.congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hm : ((a:ℂ)*w+b).im>0 := by
      simpa [Complex.im_ofReal_mul] using mul_pos ha (show 0<w.im from hw)
    simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos hm,move]
  refine ⟨fun z => AnalyticAt.meromorphicAt (hh z),Eventually.of_forall hh,?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have ht : Tendsto (fun z => Δ z ^ n * jv (move a b ha z)) atImInfty (𝓝 0) := by
    have h := (dlim.pow n).mul (move_jlim (b:=b) ha hn)
    rw [mul_zero] at h
    apply h.congr
    intro z
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero n (qq_ne _))]
  exact ⟨n,ht.isBigO_one ℝ⟩

theorem second_lim (hN : 1<N) :
    Tendsto (fun z => qq z ^ N * second hN z) atImInfty (𝓝 1) := by
  have hm : mulN hN = move (N:ℝ) 0 (by exact_mod_cast (show 0<N by omega)) := by
    funext z
    apply UpperHalfPlane.ext
    simp [mulN,move]
  have ht : Tendsto (mulN hN) atImInfty atImInfty := by rw [hm]; exact move_top _
  apply (jlim.comp ht).congr
  intro z
  have he : qq (mulN hN z) = qq z ^ N := by
    unfold qq Function.Periodic.qParam
    rw [←Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_one,div_one]
    change _ * ((N:ℂ)*z) = _
    ring
  rw [Function.comp_apply,he]
  rfl

theorem regular_second (hN : 1<N) (γ : SL(2,ℤ)) :
    Regular (fun z => second hN (γ • z)) := by
  by_cases hγ : γ ∈ Gamma0 N
  · have hm : mulN hN = move (N:ℝ) 0 (by exact_mod_cast (show 0<N by omega)) := by
      funext z
      apply UpperHalfPlane.ext
      simp [mulN,move]
    rw [show (fun z => second hN (γ • z)) = second hN from funext (fixed_second hN γ hγ)]
    unfold second
    rw [hm]
    exact regular_move (b:=0) _
  obtain ⟨a,b,ha,_,he⟩ := triangular hN γ hγ
  simp only [he]
  exact regular_move _

theorem second_distinct (hN : 1<N) (γ : SL(2,ℤ)) (hγ : γ ∉ Gamma0 N) :
    ∀ᶠ z in atImInfty, second hN z ≠ second hN (γ • z) := by
  obtain ⟨a,b,ha,hn,he⟩ := triangular hN γ hγ
  have ht := (second_lim hN).sub (move_jlim (b:=b) ha hn)
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_ne one_ne_zero] with z hz
  intro h
  rw [he] at h
  exact hz (by rw [h,sub_self])

theorem level_rep (hN : 1 < N) {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2,ℤ), γ ∈ Gamma0 N → ∀ z, f (γ • z) = f z)
    (hr : ∀ γ : SL(2,ℤ), Regular (fun z => f (γ • z))) : Rep (second hN) f := by
  let : NeZero N := ⟨by omega⟩
  let I := SL(2,ℤ) ⧸ Gamma0 N
  let : Fintype I := Fintype.ofFinite _
  let e : I := QuotientGroup.mk (1 : SL(2,ℤ))
  let r (i : I) : SL(2,ℤ) := if i=e then 1 else i.out⁻¹
  have he : r e = 1 := ite_eq_left rfl
  have hR (i : I) : (QuotientGroup.mk ((r i)⁻¹) : I)=i := by
    by_cases h : i=e
    · rw [h,he,inv_one]
    simp only [r,ite_eq_right h,inv_inv]
    exact Quotient.out_eq i
  let t (i : I) (z : ℍ) := second hN (r i • z)
  let F (i : I) (z : ℍ) := f (r i • z)
  have hperm : Permutes t F := by
    intro γ
    let π : Equiv.Perm I := MulAction.toPerm γ⁻¹
    have hg (i : I) : r i * γ * (r (π i))⁻¹ ∈ Gamma0 N := by
      have hm : (QuotientGroup.mk ((r i*γ)⁻¹) : I) =
          (QuotientGroup.mk ((r (π i))⁻¹) : I) := by
        rw [hR,mul_inv_rev]
        change γ⁻¹ • (QuotientGroup.mk ((r i)⁻¹) : I) = _
        rw [hR]
        rfl
      simpa only [inv_inv] using (QuotientGroup.eq.mp hm)
    have hi (i : I) (z : ℍ) : r i • (γ • z) =
        (r i*γ*(r (π i))⁻¹) • (r (π i) • z) := by
      rw [←mul_smul,←mul_smul,inv_mul_cancel_right]
    exact ⟨π,fun i z => (congrArg (second hN) (hi i z)).trans (fixed_second hN _ (hg i) _),
      fun i z => (congrArg f (hi i z)).trans (hf _ (hg i) _)⟩
  have hd (i : I) (hi : i ≠ e) : ∀ᶠ z in atImInfty, t e z ≠ t i z := by
    have ho : r i ∉ Gamma0 N := by
      intro h
      apply hi
      rw [←hR i]
      exact QuotientGroup.eq.mpr (by simpa only [inv_inv,mul_one] using h)
    simpa only [t,he,one_smul] using second_distinct hN _ ho
  have hh := sheet (t:=t) (F:=F) (fun i => regular_second hN (r i))
    (fun i => hr (r i)) hperm e hd
  simpa only [t,F,he,one_smul] using hh

end DotsMod
#print axioms DotsMod.triangular
#print axioms DotsMod.regular_second
#print axioms DotsMod.second_distinct
#print axioms DotsMod.level_rep
