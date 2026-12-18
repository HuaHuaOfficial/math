import ReceiverNormTiles
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! RR22b. The norm of an actual weight-twelve form over CP318's r+1 branches.
No modular polynomial or transformation law over the new level is presupposed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Center.Receiver.CM.QSeries.Wheel
open scoped MatrixGroups Topology Manifold Classical
open UpperHalfPlane SlashInvariantForm Filter Function ModularForm
variable {r : ℕ} [Fact r.Prime]

theorem slashS (f : ModularForm 𝒮ℒ 12) :
    (orbit r f ∣[((12*(r+1):ℕ):ℤ)] ModularGroup.S) = orbit r f := by
  funext z
  rw [SL_slash_apply,orbitS]
  have hn := UpperHalfPlane.ne_zero z
  rw [show denom ModularGroup.S z=(z:ℂ) by simp [denom],_root_.zpow_neg,zpow_natCast]
  field_simp

theorem slashT (f : ModularForm 𝒮ℒ 12) :
    (orbit r f ∣[((12*(r+1):ℕ):ℤ)] ModularGroup.T) = orbit r f := by
  funext z
  rw [SL_slash_apply,orbitT]
  simp [denom]

theorem transport (f : ModularForm 𝒮ℒ 12) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, 0 < z.im → 0 < (g z).im) :
    MDiff (fun z : ℍ => f ⟨g z,h z z.im_pos⟩) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hf := UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (f:ℍ→ℂ) from f.holo')
  refine (hf.comp hg.differentiableOn (fun z hz => h z hz)).congr ?_
  intro z hz
  simp [Function.comp_def,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos (h z hz)]

theorem strand_holo (f : ModularForm 𝒮ℒ 12) (i : Option (ZMod r)) : MDiff (strand f i) := by
  unfold strand
  refine mdifferentiable_const.mul ?_
  cases i with
  | none =>
    exact transport f (fun z => r*z) (by fun_prop)
      (fun z hz => (tile r none ⟨z,hz⟩).im_pos)
  | some i =>
    exact transport f (fun z => (z+i.val)/r) (by fun_prop)
      (fun z hz => (tile r (some i) ⟨z,hz⟩).im_pos)

theorem norm_holo (f : ModularForm 𝒮ℒ 12) : MDiff (orbit r f) := by
  have h (s : Finset (Option (ZMod r))) :
      MDiff (fun z : ℍ => ∏ i ∈ s, strand f i z) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact mdifferentiable_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (strand_holo f i).mul ih
  exact h Finset.univ

theorem tile_bound (i : Option (ZMod r)) (z : ℍ) : z.im ≤ r*(tile r i z).im := by
  have hr : (1:ℝ)≤r := by exact_mod_cast (Fact.out:r.Prime).one_le
  have hp : (0:ℝ)<r := by linarith
  change z.im ≤ r*(↑(tile r i z):ℂ).im
  cases i with
  | none =>
    rw [south,Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
    exact (le_mul_of_one_le_left z.im_pos.le hr).trans
      (le_mul_of_one_le_left (mul_pos hp z.im_pos).le hr)
  | some i =>
    rw [north,←Complex.ofReal_natCast r,Complex.div_ofReal_im,Complex.add_im,
      Complex.natCast_im,add_zero,mul_div_cancel₀ _ hp.ne']
    exact le_rfl

theorem tile_tendsto (i : Option (ZMod r)) : Tendsto (tile r i) atImInfty atImInfty := by
  have hr : (0:ℝ)<r := by exact_mod_cast (Fact.out:r.Prime).pos
  intro s hs
  obtain ⟨t,ht⟩ := (atImInfty_mem _).mp hs
  refine (atImInfty_mem _).mpr ⟨r*t,fun z hz => ht (tile r i z) ?_⟩
  exact (mul_le_mul_iff_right₀ hr).mp (hz.trans (tile_bound i z))

theorem norm_bdd (f : ModularForm 𝒮ℒ 12) : IsBoundedAtImInfty (orbit r f) := by
  let a (i : Option (ZMod r)) :=
    (if i=none then (r:ℂ)^12 else 1)*(qExpansion 1 f).coeff 0
  have ht (i : Option (ZMod r)) : Tendsto (strand f i) atImInfty (𝓝 (a i)) :=
    tendsto_const_nhds.mul
      ((ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL).comp
        (tile_tendsto i))
  exact (tendsto_finsetProd (f:=strand f) (a:=a) Finset.univ (fun i _ => ht i)).isBigO_one ℝ

def norm (r : ℕ) [Fact r.Prime] (f : ModularForm 𝒮ℒ 12) :
    ModularForm 𝒮ℒ ((12*(r+1):ℕ):ℤ) where
  toFun := orbit r f
  slash_action_eq' A hA := by
    obtain ⟨A,rfl⟩ := hA
    exact slash_action_generators_SL2Z (slashS f) (slashT f) A
  holo' := norm_holo f
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (slashS f) (slashT f)]
    exact norm_bdd f

#print axioms norm
end DotsCurve.Center.Receiver.CM.QSeries.Wheel
end

/-! RR22c. Level-one weight 12d section as an explicit degree ≤ d polynomial in Δ/E₄³. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Center.Receiver.CM.QSeries.Wheel
open scoped MatrixGroups Topology Manifold Classical
open UpperHalfPlane SlashInvariantForm Filter Function ModularForm EisensteinSeries Polynomial
local notation "Δ" => ModularForm.discriminant

def mon (d : ℕ) : ModularForm 𝒮ℒ ((12*d:ℕ):ℤ) :=
  ModularForm.mcast (by push_cast;ring) (E₄.pow (3*d))

theorem mon_apply (d : ℕ) (z : ℍ) : mon d z = (E₄ z ^ 3)^d := by
  change (E₄.pow (3*d)) z = _
  rw [ModularForm.coe_pow,Pi.pow_apply,pow_mul]

theorem mon_zero (d : ℕ) : (qExpansion 1 (mon d)).coeff 0 = 1 := by
  change (qExpansion 1 (E₄.pow (3*d))).coeff 0 = 1
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,E_qExpansion_coeff_zero _ ⟨2,rfl⟩,one_pow]

theorem step (d : ℕ) (f : ModularForm 𝒮ℒ ((12*(d+1):ℕ):ℤ)) :
    ∃ c : ℂ, ∃ g : ModularForm 𝒮ℒ ((12*d:ℕ):ℤ), ∀z : ℍ,
      f z = c*(E₄ z^3)^(d+1)+Δ z*g z := by
  let c := (qExpansion 1 f).coeff 0
  let u := f - c • mon (d+1)
  have hu : (qExpansion 1 u).coeff 0=0 := by
    change (qExpansion 1 (⇑f-⇑(c • mon (d+1)))).coeff 0 = 0
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,map_sub,
      PowerSeries.coeff_smul,mon_zero,smul_eq_mul,mul_one]
    exact sub_self _
  let v := ModularForm.toCuspForm u hu
  let g := CuspForm.discriminantEquiv v
  refine ⟨c,ModularForm.mcast (by push_cast;ring) g,fun z => ?_⟩
  have he : Δ z * g z = f z-c*mon (d+1) z :=
    discriminant_mul_discriminantEquiv_apply v z
  change f z = c*(E₄ z^3)^(d+1)+Δ z*g z
  rw [he,mon_apply]
  ring

theorem span (d : ℕ) (f : ModularForm 𝒮ℒ ((12*d:ℕ):ℤ)) :
    ∃ p : ℂ[X], p.natDegree≤d ∧ ∀ z : ℍ,
      E₄ z≠0 → f z=(E₄ z^3)^d*p.eval (chartFn z) := by
  induction d with
  | zero =>
    obtain ⟨c,h⟩ := ModularFormClass.levelOne_weight_zero_const f
    exact ⟨C c,by rw [natDegree_C],fun z _ => by
      rw [pow_zero,one_mul,eval_C];exact congrFun h z⟩
  | succ d ih =>
    obtain ⟨c,g,hg⟩ := step d f
    obtain ⟨p,hp,he⟩ := ih g
    refine ⟨p*X+C c,?_,fun z hz => ?_⟩
    · rw [natDegree_add_C]
      exact natDegree_mul_le_of_le hp natDegree_X.le
    rw [hg,he z hz,eval_add,eval_mul,eval_X,eval_C,chartFn,pow_succ]
    field_simp
    ring

#print axioms step
#print axioms span
end DotsCurve.Center.Receiver.CM.QSeries.Wheel
end

/-! RR22d. Actual complex reciprocal-j correspondence over a prime.
Lagrange interpolation in the scalar pencil gives a single polynomial in
both orientations.  The reverse identity uses literally the north-zero
child of the south child, not a presumed symmetry of the equation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsCurve.Center.Receiver.CM.QSeries.Wheel
open scoped MatrixGroups Topology Classical
open UpperHalfPlane SlashInvariantForm Filter Function ModularForm EisensteinSeries
open Polynomial Polynomial.Bivariate
local notation "Δ" => ModularForm.discriminant
local notation "BP" => Polynomial (Polynomial ℂ)
variable {r : ℕ} [Fact r.Prime]

def pencil (t : ℂ) : ModularForm 𝒮ℒ 12 :=
  (CuspForm.discriminant:ModularForm 𝒮ℒ 12) -
    t • (ModularForm.mcast (by norm_num) (E₄.pow 3) : ModularForm 𝒮ℒ 12)

theorem pencil_apply (t : ℂ) (z : ℍ) : pencil t z = Δ z - t*E₄ z^3 := by
  change Δ z - t*(E₄.pow 3) z = _
  rw [ModularForm.coe_pow,Pi.pow_apply]

def product (r : ℕ) [Fact r.Prime] (z : ℍ) : ℂ[X] :=
  ∏ i : Option (ZMod r), C (if i=none then (r:ℂ)^12 else 1) *
    (C (Δ (tile r i z)) - X * C (E₄ (tile r i z)^3))

theorem product_deg (z : ℍ) : (product r z).natDegree ≤ r+1 := by
  unfold product
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Option (ZMod r), (1:ℕ) := by
      refine Finset.sum_le_sum fun i _ => (natDegree_C_mul_le _ _).trans ?_
      exact (natDegree_sub_le _ _).trans (max_le
        (by rw [natDegree_C];decide) ((natDegree_mul_C_le _ _).trans natDegree_X.le))
    _ = r+1 := by simp

theorem product_eval (z : ℍ) (t : ℂ) : (product r z).eval t = norm r (pencil t) z := by
  change (product r z).eval t = ∏ i : Option (ZMod r), strand (pencil t) i z
  simp only [product,eval_prod,eval_mul,eval_C,eval_sub,eval_X,strand,pencil_apply]

theorem root (z : ℍ) (i : Option (ZMod r)) (hi : E₄ (tile r i z)≠0) :
    (product r z).eval (chartFn (tile r i z)) = 0 := by
  rw [product_eval]
  change (∏ j : Option (ZMod r), strand _ j z)=0
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [strand,pencil_apply,chartFn,div_mul_cancel₀ _ (pow_ne_zero _ hi),sub_self,mul_zero]

theorem nonsingular (z : ℍ) : (product r z).eval 0 ≠ 0 := by
  rw [product_eval]
  change (∏ j : Option (ZMod r), strand _ j z)≠0
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [strand,pencil_apply,zero_mul,sub_zero]
  refine mul_ne_zero ?_ (discriminant_ne_zero _)
  split
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero)
  · exact one_ne_zero

theorem chart_some : ∃ z : ℍ, E₄ z≠0 := by
  have ht := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
  rw [E_qExpansion_coeff_zero _ ⟨2,rfl⟩] at ht
  exact (ht.eventually_ne one_ne_zero).exists

theorem interpolate (r : ℕ) [Fact r.Prime] :
    ∃ H : BP, H.natDegree≤r+1 ∧ (swap H).natDegree≤r+1 ∧
    ∀ z : ℍ, E₄ z≠0 → ∀ t : ℂ,
    (product r z).eval t = (E₄ z^3)^(r+1) * H.evalEval (chartFn z) t := by
  let s := Finset.range (r+2)
  let v : ℕ → ℂ := fun i => i
  have hv : Set.InjOn v ↑s := (Nat.cast_injective (R:=ℂ)).injOn
  have hb (i : ℕ) (hi : i∈s) : (Lagrange.basis s v i).natDegree = r+1 := by
    rw [Lagrange.natDegree_basis hv hi,show s=Finset.range _ from rfl,Finset.card_range]
    omega
  choose p hp hx using (fun i : ℕ => span (r+1) (norm r (pencil (v i))))
  let H : BP := ∑ i ∈ s, C (p i)*(Lagrange.basis s v i).map C
  refine ⟨H,?_,?_,fun z hz t => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hb i hi).le)
  · simp only [H,map_sum,map_mul,swap_C,swap_map_C]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (hp i))
  have hd : (product r z).degree < (s.card:WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [show s=Finset.range _ from rfl,Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le (product_deg z)
  have he := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hv hd)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at he
  rw [he,show H=∑ i ∈ s, C (p i)*(Lagrange.basis s v i).map C from rfl,
    evalEval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,product_eval,hx i z hz,evalEval_mul,evalEval_C,evalEval_map_C,mul_assoc]

theorem equation (r : ℕ) [Fact r.Prime] :
    ∃ H : BP, H≠0 ∧ H.natDegree≤r+1 ∧ (swap H).natDegree≤r+1 ∧
    ∀ z : ℍ, E₄ z≠0 → E₄ (tile r none z)≠0 →
      H.evalEval (chartFn z) (chartFn (tile r none z)) = 0 ∧
      H.evalEval (chartFn (tile r none z)) (chartFn z) = 0 := by
  obtain ⟨H,hu,hv,h⟩ := interpolate r
  refine ⟨H,?_,hu,hv,?_⟩
  · intro hh
    obtain ⟨z,hz⟩ := chart_some
    have hh₀ := h z hz 0
    rw [hh,evalEval_zero,mul_zero] at hh₀
    exact nonsingular z hh₀
  intro z hz hw
  have hr : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  have ht : tile r (some 0) (tile r none z)=z := by
    apply UpperHalfPlane.ext
    rw [north,south,ZMod.val_zero,Nat.cast_zero,add_zero,mul_div_cancel_left₀ _ hr]
  constructor
  · have he := root z none hw
    rw [h z hz] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have he := root (tile r none z) (some 0:Option (ZMod r)) (by rw [ht];exact hz)
  rw [ht,h _ hw] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

#print axioms product_deg
#print axioms interpolate
#print axioms equation
end DotsCurve.Center.Receiver.CM.QSeries.Wheel