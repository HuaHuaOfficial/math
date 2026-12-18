import DotsCTSeed
import DotsCTChosen

/-!
# Exact detection by a specified primitive two-power character
A residual order j strictly below the Eisenstein degree h is equivalent
to one real norm equality. The case n=0 is included. The embedding into
C₂ is the chosen one, not an unspecified conjugate. We do not cancel a
nonunit factor or infer that arbitrary values interpolate.
-/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries IsUltrametricDist
open scoped Classical
local notation "K₂" => ℂ_[2]

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {n j : ℕ}

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem root_bounded (π : RootRing O n →+* K₂)
    (hc : ∀ x : O, ‖π (AdjoinRoot.of (shift O n) x)‖≤1)
    (v : RootRing O n) : ‖π v‖≤1 := by
  have ht : ‖π (character O n)‖≤1 := by
    by_contra! hh
    have h := one_lt_pow₀ hh (by positivity : (2:ℕ)^n≠0)
    rw [←norm_pow,←map_pow,half_period,map_neg,map_one,norm_neg,norm_one] at h
    exact lt_irrefl _ h
  have hr : ‖π (AdjoinRoot.root (shift O n))‖≤1 := by
    rw [character,map_add,map_one] at ht
    rw [←add_sub_cancel_left (1:K₂) (π (AdjoinRoot.root (shift O n))),sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le ht (by rw [norm_neg,norm_one]))
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective v
  induction f using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,map_add]
    exact (norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial k a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      AdjoinRoot.mk_X,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr)).trans (hc a)

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem integral_unit_norm (e : PowerSeries O →+* K₂)
    (h : ∀ f, ‖e f‖≤1) {B : PowerSeries O} (hu : IsUnit B) :
    ‖e B‖=1 := by
  obtain ⟨u,rfl⟩ := hu
  refine le_antisymm (h _) ?_
  have hf := mul_le_mul_of_nonneg_left (h (↑(u⁻¹))) (norm_nonneg (e (u : PowerSeries O)))
  rwa [←norm_mul,←map_mul,Units.mul_inv,map_one,norm_one,mul_one] at hf

private theorem norm_two_c : ‖(2:K₂)‖=1/2 := by
  have hh : ‖(2:ℚ_[2])‖=1/2 := by simpa using (Padic.norm_p (p:=2))
  have hh' : ‖algebraMap ℚ_[2] K₂ (2:ℚ_[2])‖ = 1/2 :=
    (PadicComplex.norm_extends' 2 (2:ℚ_[2])).trans hh
  rwa [map_ofNat] at hh'

private theorem radius_eval (hi : Irreducible (2:O)) (e : PowerSeries O →+* K₂)
    (h : ∀ f, ‖e f‖≤1) (hz : e (test X n)=0) :
    ‖e X‖^(2^n:ℕ)=1/2 := by
  obtain ⟨u,hu⟩ := test_residue (dvd_refl (2:PowerSeries O)) X n
  have hunit : IsUnit u := by
    rw [isUnit_iff_constantCoeff]
    have ht := congrArg (constantCoeff (R:=O)) hu
    rw [test,map_add,map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow,
      one_add_one_eq_two,map_add,map_pow,constantCoeff_X,
      zero_pow (by positivity : (2:ℕ)^n≠0),zero_add,map_mul,map_ofNat] at ht
    have hc := mul_left_cancel₀ hi.ne_zero (ht.symm.trans (mul_one _).symm)
    rw [hc]
    exact isUnit_one
  rw [hu,map_add,map_pow,map_mul,map_ofNat] at hz
  rw [←norm_pow,eq_neg_of_add_eq_zero_left hz,norm_neg,norm_mul,
    integral_unit_norm e h hunit,mul_one,norm_two_c]

private theorem near_norm {x y : K₂} (h : ‖x-y‖<‖y‖) : ‖x‖=‖y‖ := by
  calc
    ‖x‖ = ‖x-y+y‖ := by rw [sub_add_cancel]
    _ = ‖y‖ := by rw [norm_add_eq_max_of_norm_ne_norm h.ne,max_eq_right h.le]

private theorem near_iff {x y : K₂} {a : ℝ} (h : ‖x-y‖<a) :
    ‖x‖=a ↔ ‖y‖=a := by
  constructor
  · intro hx
    rw [←hx] at h
    exact (near_norm ((norm_sub_rev y x).trans_lt h)).trans hx
  intro hy
  rw [←hy] at h
  exact (near_norm h).trans hy

private theorem norm_detector (hi : Irreducible (2:O)) (e : PowerSeries O →+* K₂)
    (h : ∀ f, ‖e f‖≤1) (hr : ‖e X‖^(2^n:ℕ)=1/2)
    (f : PowerSeries O) (hj : j<2^n) :
    ‖e f‖=‖e X‖^j ↔ edgeOrder f=↑j := by
  have hp : 0<‖e X‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hzero
    rw [←hzero,zero_pow (by positivity : (2:ℕ)^n≠0)] at hr
    norm_num at hr
  have hm : ‖e X‖<1 := by
    by_contra! hl
    have := one_le_pow₀ (n:=2^n) hl
    linarith
  induction j generalizing f with
  | zero =>
    rw [Nat.cast_zero,pow_zero]
    refine ⟨fun h₀ => ?_,fun hb => integral_unit_norm e h (unit_of_order hb)⟩
    apply order_of_unit
    by_contra hn
    rw [isUnit_iff_constantCoeff] at hn
    have ht : constantCoeff f ∈ maximalIdeal O := hn
    rw [hi.maximalIdeal_eq,Ideal.mem_span_singleton] at ht
    obtain ⟨z,hz⟩ := ht
    have hh := eq_X_mul_shift_add_const f
    rw [hz,map_mul,map_ofNat] at hh
    have hlt : ‖e f‖<1 := by
      rw [hh,map_add,map_mul,map_mul,map_ofNat]
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hp.le (h _)) hm
      rw [norm_mul,norm_two_c]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num) (h _)) (by norm_num)
    exact hlt.ne h₀
  | succ j ih =>
    by_cases hu : IsUnit f
    · rw [integral_unit_norm e h hu,order_of_unit hu]
      have hh := pow_lt_pow_right_of_lt_one₀ hp hm (Nat.zero_lt_succ j)
      rw [pow_zero] at hh
      exact iff_of_false hh.ne' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)).symm
    rw [isUnit_iff_constantCoeff] at hu
    have ht : constantCoeff f ∈ maximalIdeal O := hu
    rw [hi.maximalIdeal_eq,Ideal.mem_span_singleton] at ht
    obtain ⟨z,hz⟩ := ht
    let g := mk fun i => coeff (i+1) f
    have heq : f=X*g+2*C z := by
      have hh := eq_X_mul_shift_add_const f
      rw [hz,map_mul,map_ofNat] at hh
      exact hh
    have he : edgeOrder f=1+edgeOrder g := by
      have he2 : (2:ResidueField O)=0 := by
        simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr (two_mem hi)
      have h2 : (2:PowerSeries (ResidueField O))=0 := by
        simpa only [map_ofNat,map_zero] using congrArg (C (R:=ResidueField O)) he2
      unfold edgeOrder
      rw [heq,map_add,map_mul,map_mul,map_X,map_ofNat,h2,zero_mul,add_zero,
        order_mul,order_X]
    have ha : ‖e f-e X*e g‖ < ‖e X‖^(j+1) := by
      rw [heq,map_add,map_mul,add_sub_cancel_left,map_mul,map_ofNat,norm_mul,norm_two_c]
      have hx := pow_lt_pow_right_of_lt_one₀ hp hm hj
      rw [hr] at hx
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num) (h _)) hx
    rw [near_iff ha,norm_mul,pow_succ',mul_right_inj' hp.ne']
    refine (ih g (by omega)).trans ?_
    rw [he,Nat.cast_succ,add_comm (j:ENat)]
    exact ⟨fun hx => congrArg (fun x:ENat=>1+x) hx,fun hx =>
      le_antisymm ((ENat.add_le_add_iff_left (by simp : (1:ENat)≠⊤)).mp hx.le)
        ((ENat.add_le_add_iff_left (by simp : (1:ENat)≠⊤)).mp hx.ge)⟩

variable [IsAdicComplete (maximalIdeal O) O]
    {θ : AddChar (ZMod (2^(n+1))) K₂}

theorem norm_iff (hi : Irreducible (2:O)) {π : RootRing O n →+* K₂}
    (hc : ∀ x : O, ‖π (AdjoinRoot.of (shift O n) x)‖≤1)
    (hθ : π (character O n)=θ 1) (f : PowerSeries O) (hj : j<2^n) :
    ‖π (specialize (two_mem hi) n f)‖=‖θ 1-1‖^j ↔ edgeOrder f=↑j := by
  let e := π.comp (specialize (two_mem hi) n)
  have h (w : PowerSeries O) : ‖e w‖≤1 := root_bounded π hc _
  have hz : e (test X n)=0 := by
    rw [show e = π.comp (specialize (two_mem hi) n) by rfl, RingHom.comp_apply,(specialize_kernel _ n _).mpr (dvd_refl _),map_zero]
  have he : e X=θ 1-1 := by
    have hx : e (1+X)=θ 1 := by
      rw [show e = π.comp (specialize (two_mem hi) n) by rfl, RingHom.comp_apply,specialize_generator,hθ]
    rwa [map_add,map_one,add_comm,←eq_sub_iff_add_eq] at hx
  rw [←he]
  exact norm_detector hi e h (radius_eval hi e h hz) f hj

private theorem dyadic_bound {π : RootRing ℤ_[2] n →+* K₂}
    (hc : ∀ x : ℤ_[2], π (AdjoinRoot.of (shift ℤ_[2] n) x)=
      algebraMap ℚ_[2] ℂ_[2] (algebraMap ℤ_[2] ℚ_[2] x))
    (x : ℤ_[2]) : ‖π (AdjoinRoot.of (shift ℤ_[2] n) x)‖≤1 := by
  rw [hc]
  exact ((PadicComplex.norm_extends' 2 (x:ℚ_[2])).trans (PadicInt.norm_coe x)).trans_le
    (PadicInt.norm_le_one _)

theorem dyadic_radius (hθ : θ.IsPrimitive) : ‖θ 1-1‖^(2^n:ℕ)=1/2 := by
  have hi : Irreducible (2:ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)
  obtain ⟨π,_,hc,hπ⟩ := chosen_dyadic hθ
  let e := π.comp (specialize (two_mem hi) n)
  have h (w : PowerSeries ℤ_[2]) : ‖e w‖≤1 := root_bounded π (dyadic_bound hc) _
  have hz : e (test X n)=0 := by
    rw [show e = π.comp (specialize (two_mem hi) n) by rfl, RingHom.comp_apply,(specialize_kernel _ n _).mpr (dvd_refl _),map_zero]
  have he : e X=θ 1-1 := by
    have hx : e (1+X)=θ 1 := by
      rw [show e = π.comp (specialize (two_mem hi) n) by rfl, RingHom.comp_apply,specialize_generator,hπ]
    rwa [map_add,map_one,add_comm,←eq_sub_iff_add_eq] at hx
  rw [←he]
  exact radius_eval hi e h hz

theorem finite_norm_iff (hθ : θ.IsPrimitive) (hj : j<2^n)
    (s : Finset ℕ) (x : ℕ → ℤ_[2]) :
    ‖∑ i∈s, algebraMap ℚ_[2] K₂ (x i:ℚ_[2])*θ (i : ZMod (2^(n+1)))‖=‖θ 1-1‖^j ↔
    edgeOrder (∑ i∈s, C (x i)*(1+X)^i)=↑j := by
  have hi : Irreducible (2:ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)
  obtain ⟨π,_,hc,hπ⟩ := chosen_dyadic hθ
  rw [←norm_iff hi (dyadic_bound hc) hπ _ hj]
  suffices he : (∑ i∈s, algebraMap ℚ_[2] K₂ (x i:ℚ_[2])*θ (i:ZMod (2^(n+1)))) =
      π (specialize (two_mem hi) n (∑ i∈s, C (x i)*(1+X)^i)) by rw [he]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hx := specialize_polynomial (two_mem hi) n (Polynomial.C (x i))
  rw [Polynomial.coe_C] at hx
  rw [map_mul,map_mul,map_pow,specialize_generator,map_pow,hπ,hx,
    ←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one]
  exact congrArg (fun t => t * θ (i:ZMod (2^(n+1)))) (hc (x i)).symm

theorem half_norm_iff (hθ : θ.IsPrimitive) (hj : j<2^n)
    (b : ZMod (2^(n+1)) → ℤ_[2]) :
    ‖∑ i∈Finset.range (2^n), algebraMap ℚ_[2] K₂ (b i:ℚ_[2])*θ (i:ZMod (2^(n+1)))‖ =
      ‖θ 1-1‖^j ↔
    edgeOrder (∑ i∈Finset.range (2^n), C (b i)*(1+X)^i)=↑j :=
  finite_norm_iff hθ hj _ (fun i => b i)

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.root_bounded
#print axioms DotsCurve.Horizontal.norm_iff
#print axioms DotsCurve.Horizontal.dyadic_radius
#print axioms DotsCurve.Horizontal.finite_norm_iff
#print axioms DotsCurve.Horizontal.half_norm_iff
end