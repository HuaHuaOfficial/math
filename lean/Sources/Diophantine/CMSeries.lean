import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import DotsPrimeCount
import ReceiverCMHeckeQ

/-! CP316. On the actual integral Euler coefficients the very crude
finite-field estimate from the entire affine plane suffices. Thus we do
not use the Hasse bound, Deligne, or a modularity theorem to construct the
convergent analytic primitive and verify its additive Hecke identity. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open TateImage Finset
open scoped Classical

variable {m : ℚ} {N p q : ℕ} {b : ℕ → ℤ}

def Allow (N : ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣N → |b p|≤(p:ℤ)^2

def coeff (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℂ := a m N b n / (n:ℂ)
def eichlerDisk (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, coeff m N b n * t^n

theorem norm_coeff (m : ℚ) (hb : Allow N b) (n : ℕ) :
    ‖coeff m N b n‖ ≤ (n:ℝ)^2 := by
  by_cases hn : n=0
  · subst n;simp [coeff]
  rw [coeff,norm_div,Complex.norm_natCast,Complex.norm_intCast,
    div_le_iff₀ (by positivity : (0:ℝ)<n),←pow_succ]
  exact_mod_cast a_bound (m:=m) hb n

theorem absolutely (m : ℚ) (hb : Allow N b) {t : ℂ} (ht : ‖t‖<1) :
    Summable (fun n : ℕ => coeff m N b n * t^n) := by
  refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 2 ht) ?_
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_coeff m hb n) (pow_nonneg (norm_nonneg _) _)

/-- This is exactly the weight-2 Hecke relation after a single integration.
It includes n=0 (there is no integration constant). -/
theorem primitive_relation (m : ℚ) (b : ℕ → ℤ) [Fact q.Prime] (h : ¬q∣N)
    (n : ℕ) :
    (q:ℂ)*coeff m N b (q*n) + (if q∣n then coeff m N b (n/q) else 0)
      = (pointTrace m q:ℂ)*coeff m N b n := by
  by_cases hn : n=0
  · subst n; simp [coeff]
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [coeff,a_good h,Nat.cast_mul]
  by_cases hd : q∣n
  · obtain ⟨k,rfl⟩ := hd
    have hq' := (Fact.out : q.Prime).pos
    have hk : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hn)
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hq',coeff,Int.cast_sub,
      Int.cast_mul, Int.cast_natCast,Nat.cast_mul]
    field_simp; ring
  · simp only [hd,ite_false,sub_zero,add_zero,Int.cast_mul,coeff]
    field_simp

theorem root_filter {ζ : ℂ} (h : IsPrimitiveRoot ζ q) (t : ℂ) (n : ℕ) :
    (∑ i ∈ range q,(t*ζ^i)^n) = if q∣n then (q:ℂ)*t^n else 0 := by
  calc
    _ = t^n * ∑ i ∈ range q, (ζ^n)^i := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_pow,pow_right_comm]
    _ = _ := by
      by_cases hd : q∣n
      · rw [(h.pow_eq_one_iff_dvd n).mpr hd]
        simp [hd,mul_comm]
      · have hn : ζ^n≠1 := mt (h.pow_eq_one_iff_dvd n).mp hd
        have hv : (ζ^n)^q=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
        rw [ite_eq_right hd,geom_sum_eq hn,hv,sub_self,zero_div,mul_zero]

theorem hecke_disk (m : ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N)
    {t ζ : ℂ} (ht : ‖t‖<1) (hz : IsPrimitiveRoot ζ q) :
    eichlerDisk m N b ((t^q)^q) + ∑ i ∈ range q, eichlerDisk m N b (t*ζ^i) =
    (pointTrace m q:ℂ)*eichlerDisk m N b (t^q) := by
  have hp := (Fact.out : q.Prime).pos
  have hj : Function.Injective (fun n : ℕ => q*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  have hc (n : ℕ) (hn : n∉Set.range (fun i : ℕ => q*i)) : ¬ q ∣ n :=
    fun h => let ⟨j,hj⟩ := h; hn ⟨j,hj.symm⟩
  have hl {u : ℂ} (hu : ‖u‖<1) : ‖u^q‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hp.ne'
  have ha : HasSum (fun n : ℕ => (if q∣n then coeff m N b (n/q) else 0)*(t^q)^n)
      (eichlerDisk m N b ((t^q)^q)) := by
    refine (hj.hasSum_iff (fun n hn => ?_)).mp ?_
    · rw [ite_eq_right (hc n hn),zero_mul]
    refine (absolutely m hb (hl (hl ht))).hasSum.congr_fun (fun n => ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp,
      pow_mul (t^q) q n]
  let f (i n : ℕ) := coeff m N b n * (t*ζ^i)^n
  have hf : HasSum (fun n => ∑ i ∈ range q,f i n)
      (∑ i ∈ range q, eichlerDisk m N b (t*ζ^i)) := by
    refine hasSum_sum (f:=f) (fun i _ => (absolutely m hb ?_).hasSum)
    rw [norm_mul,norm_pow,hz.norm'_eq_one hp.ne',one_pow,mul_one]
    exact ht
  have hs (n : ℕ) :
      (∑ i ∈ range q, f i n) =
      coeff m N b n * (if q∣n then (q:ℂ)*t^n else 0) := by
    unfold f
    rw [←Finset.mul_sum,root_filter hz]
  have hd : HasSum (fun n : ℕ => (q:ℂ)*coeff m N b (q*n) * (t^q)^n)
      (∑ i ∈ range q, eichlerDisk m N b (t*ζ^i)) := by
    refine ((hj.hasSum_iff (f:=fun n => ∑ i ∈ range q,f i n) ?_).mpr hf).congr_fun ?_
    · intro n hn; rw [hs,ite_eq_right (hc n hn),mul_zero]
    intro n
    simp only [Function.comp_apply,hs, dvd_mul_right, ite_true,pow_mul]
    ring
  refine (ha.add hd).unique ?_
  refine ((absolutely m hb (hl ht)).hasSum.mul_left (pointTrace m q:ℂ)).congr_fun ?_
  intro n
  simp only [←mul_assoc,←primitive_relation m b hq]
  ring

open UpperHalfPlane
open scoped Real

def eichler (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (z : ℂ) : ℂ :=
  eichlerDisk m N b (Complex.exp (2 * π * Complex.I * z))

def branch (q : ℕ) (z : ℂ) : Option (Fin q) → ℂ
  | none => q*z
  | some i => (z + (i.val:ℂ)) / q

theorem branch_pos [Fact q.Prime] (z : ℍ) (i : Option (Fin q)) :
    0 < (branch q z i).im := by
  have h : (0:ℝ) < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  cases i with
  | none =>
    rw [branch,←Complex.ofReal_natCast,Complex.im_ofReal_mul]
    exact mul_pos h z.im_pos
  | some i =>
    simp only [branch, Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos z.im_pos h

theorem hecke (m : ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N)
    (z : ℍ) : (∑ i, eichler m N b (branch q z i)) =
    (pointTrace m q:ℂ)*eichler m N b z := by
  let t := Function.Periodic.qParam (q:ℝ) (z:ℂ)
  let ζ := Complex.exp (2 * π * Complex.I / q)
  have hq' := (Fact.out : q.Prime).ne_zero
  have hq'' : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq'
  have hz : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp _ hq'
  have ht : ‖t‖<1 := UpperHalfPlane.norm_qParam_lt_one q z
  have htq : t^q = Complex.exp (2*π*Complex.I*z) := by
    unfold t Function.Periodic.qParam
    rw [Complex.ofReal_natCast,←Complex.exp_nat_mul,mul_div_cancel₀ _ hq'']
  have htqq : (t^q)^q = Complex.exp (2*π*Complex.I*((q:ℂ)*z)) := by
    rw [htq,←Complex.exp_nat_mul]
    congr 1; ring
  have he (i : ℕ) : t*ζ^i = Complex.exp (2*π*Complex.I*(((z:ℂ)+(i:ℂ))/(q:ℂ))) := by
    unfold t ζ Function.Periodic.qParam
    rw [Complex.ofReal_natCast,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1; ring
  rw [Fintype.sum_option]
  have hh := hecke_disk m hb hq ht hz
  rw [htqq,htq,←Fin.sum_univ_eq_sum_range] at hh
  simp only [he] at hh
  exact hh

/-- With a *single* period projection and a single differential scale, the
trace relation is addition in the target group, not multiplication of values. -/
theorem hecke_image {G : Type*} [AddCommGroup G] (U : ℂ →+ G) (c : ℂ)
    (m : ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N) (z : ℍ) :
    (∑ i, U (c*eichler m N b (branch q z i))) =
      pointTrace m q • U (c*eichler m N b z) := by
  rw [←map_sum,←Finset.mul_sum,hecke m hb hq,←map_zsmul,zsmul_eq_mul,mul_left_comm c]

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.absolutely
#print axioms DotsCurve.Center.Receiver.CM.QSeries.hecke_disk
#print axioms DotsCurve.Center.Receiver.CM.QSeries.hecke
#print axioms DotsCurve.Center.Receiver.CM.QSeries.hecke_image
end
