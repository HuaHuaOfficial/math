import ReceiverNormForms
import Mathlib.RingTheory.PowerSeries.Expand

/-! RR22e. Product and sharp tail uniqueness for the actual complex q-series.
We do not analytically continue a formal chart across its poles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Wheel
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm
local notation "𝕢" => Periodic.qParam
local notation "CP" => PowerSeries ℂ
variable {r : ℕ} [Fact r.Prime]

def QAt (f : ℍ → ℂ) (p : CP) : Prop := ∀ z : ℍ,
    HasSum (fun n : ℕ => p.coeff n * (𝕢 1 z)^n) (f z)

namespace QAt
variable {f g : ℍ → ℂ} {p q : CP}

theorem full {k : ℤ} (f : ModularForm 𝒮ℒ k) : QAt f (qExpansion 1 f) := by
  let _ : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  exact ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL

theorem const (c : ℂ) : QAt (fun _ => c) (PowerSeries.C c) := by
  intro z
  have h : HasSum (fun n : ℕ => if n=0 then c else 0) c := hasSum_ite_eq 0 c
  refine h.congr_fun ?_
  intro n
  rw [PowerSeries.coeff_C]
  split <;> simp_all

theorem add (hf : QAt f p) (hg : QAt g q) : QAt (f+g) (p+q) := by
  intro z
  simpa only [Pi.add_apply,map_add,add_mul] using (hf z).add (hg z)

theorem mul (hf : QAt f p) (hg : QAt g q) : QAt (f*g) (p*q) := by
  intro z
  have h := (hf z).summable
  have k := (hg z).summable
  have hm := summable_sum_mul_antidiagonal_of_summable_norm' h.norm h k.norm k
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.norm k.norm
  rw [(hf z).tsum_eq,(hg z).tsum_eq] at ht
  rw [Pi.mul_apply,ht]
  refine hm.hasSum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [←hh,pow_add]
  ring

theorem expand (hf : QAt f p) : QAt (f ∘ tile r none)
    (PowerSeries.expand r (Fact.out:r.Prime).ne_zero p) := by
  intro z
  have hr := (Fact.out:r.Prime).ne_zero
  have h : Injective (fun a : ℕ => r*a) :=
    fun _ _ he => mul_left_cancel₀ hr he
  refine (h.hasSum_iff ?_).mp ?_
  · intro i hi
    have h0 : ¬r∣i := fun ⟨a,ha⟩ => hi ⟨a,ha.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h0,zero_mul]
  have he : 𝕢 1 (tile r none z) = (𝕢 1 z)^r := by
    unfold Periodic.qParam
    rw [south,← Complex.exp_nat_mul]
    congr 1
    ring
  change HasSum (fun j : ℕ => PowerSeries.coeff (r*j) (PowerSeries.expand r hr p) *
    (𝕢 1 z)^(r*j)) (f (tile r none z))
  simpa only [PowerSeries.coeff_expand_mul,pow_mul,he] using hf (tile r none z)

theorem zero_of_eventually (hf : QAt f p) (hz : ∀ᶠ z in atImInfty, f z=0) : p=0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let u (z : ℍ) := f z / (𝕢 1 z)^k
    have ht : Tendsto u atImInfty (𝓝 (p.coeff k)) := by
      have hs (z : ℍ) : HasSum (fun n : ℕ => p.coeff (n+k) • (𝕢 1 z)^n) (u z) := by
        have h := (hasSum_nat_add_iff' k).mpr (hf z)
        have hsum : (∑ i ∈ Finset.range k, p.coeff i * (𝕢 1 z)^i) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi),zero_mul]
        rw [hsum,sub_zero] at h
        have hn : 𝕢 1 z ≠ 0 := Complex.exp_ne_zero _
        refine (h.div_const ((𝕢 1 z)^k)).congr_fun fun n => ?_
        rw [smul_eq_mul,pow_add,←mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
      simpa only [zero_add] using
        (tendsto_atImInfty_of_hasSum_qExpansion (c:=fun n => p.coeff (n+k)) one_pos hs)
    have h0 : Tendsto u atImInfty (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with z h
      simp only [u,h,zero_div]
    exact tendsto_nhds_unique ht h0

theorem value_zero (hf : QAt f p) (he : p=0) (z : ℍ) : f z=0 := by
  apply HasSum.unique (hf z)
  simp [he]

end QAt
#print axioms QAt.zero_of_eventually
#print axioms QAt.expand
#print axioms QAt.mul
end DotsCurve.Center.Receiver.CM.QSeries.Wheel
end

/-! RR22f. The two complex analytic branches and their genuine q-expansions.
Equality of an arbitrary polynomial germ is equivalent to the pointwise
identity wherever both charts have denominators, even across other poles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCurve.Center.Receiver.CM.QSeries.Wheel
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm Polynomial EisensteinSeries
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "BP" => Polynomial (Polynomial ℂ)

def ChartRatio (W : ℍ → Prop) (f : ℍ → ℂ) (p : CP) : Prop :=
  ∃ (a b : ℍ → ℂ) (v : CP), QAt a (p*v) ∧ QAt b v ∧
    ∀ z, W z → a z = f z*b z ∧ b z≠0

namespace ChartRatio
variable {W : ℍ → Prop} {f g : ℍ → ℂ} {p q : CP}

theorem zero (hf : ChartRatio W f p) (hW : ∀ᶠ z in atImInfty, W z) :
    p=0 ↔ ∀ z, W z → f z = 0 := by
  obtain ⟨a,b,v,ha,hb,h⟩ := hf
  constructor
  · intro hp z hz
    have hz' := ha.value_zero (by rw [hp,zero_mul]) z
    rw [(h z hz).1] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (h z hz).2
  intro he
  obtain ⟨z,hz⟩ := hW.exists
  have hv : v≠0 := fun hv => (h z hz).2 (hb.value_zero hv z)
  refine (mul_eq_zero.mp ?_).resolve_right hv
  apply ha.zero_of_eventually
  filter_upwards [hW] with t ht
  rw [(h t ht).1,he t ht,zero_mul]

theorem const (c : ℂ) : ChartRatio W (fun _ => c) (PowerSeries.C c) := by
  refine ⟨fun _ => c,fun _ => 1,PowerSeries.C 1,?_,QAt.const 1,?_⟩
  · rw [map_one,mul_one]
    exact QAt.const c
  · intro z _
    exact ⟨(mul_one c).symm,one_ne_zero⟩

theorem add (hf : ChartRatio W f p) (hg : ChartRatio W g q) :
    ChartRatio W (fun z => f z+g z) (p+q) := by
  obtain ⟨a,b,v,ha,hb,h⟩ := hf
  obtain ⟨c,d,w,hc,hd,h'⟩ := hg
  refine ⟨a*d+c*b,b*d,v*w,?_,hb.mul hd,?_⟩
  · rw [show (p+q)*(v*w)=p*v*w+q*w*v by ring]
    exact (ha.mul hd).add (hc.mul hb)
  intro z hz
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,(h z hz).1,(h' z hz).1]
  exact ⟨by ring,mul_ne_zero (h z hz).2 (h' z hz).2⟩

theorem mul (hf : ChartRatio W f p) (hg : ChartRatio W g q) :
    ChartRatio W (fun z => f z*g z) (p*q) := by
  obtain ⟨a,b,v,ha,hb,h⟩ := hf
  obtain ⟨c,d,w,hc,hd,h'⟩ := hg
  refine ⟨a*c,b*d,v*w,?_,hb.mul hd,?_⟩
  · rw [show p*q*(v*w)=p*v*(q*w) by ring]
    exact ha.mul hc
  intro z hz
  rw [Pi.mul_apply,Pi.mul_apply,(h z hz).1,(h' z hz).1]
  exact ⟨by ring,mul_ne_zero (h z hz).2 (h' z hz).2⟩

def sub (p : CP) : ℂ[X] →+* CP := eval₂RingHom PowerSeries.C p
def both (p q : CP) : BP →+* CP := eval₂RingHom (sub p) q

theorem poly (hf : ChartRatio W f p) (P : ℂ[X]) :
    ChartRatio W (fun z => P.eval (f z)) (sub p P) := by
  induction P using Polynomial.recOnHorner with
  | M0 =>
    simp only [eval_zero,map_zero]
    simpa only [map_zero] using (const (W:=W) 0)
  | MC u d _ _ ih =>
    simp only [eval_add,eval_C,map_add,show sub p (C d)=PowerSeries.C d from eval₂_C _ _]
    exact ih.add (const _)
  | MX u _ ih =>
    simp only [eval_mul,eval_X,map_mul,show sub p X=p from eval₂_X _ _]
    exact ih.mul hf

theorem double (hf : ChartRatio W f p) (hg : ChartRatio W g q) (H : BP) :
    ChartRatio W (fun z => H.evalEval (f z) (g z)) (both p q H) := by
  induction H using Polynomial.recOnHorner with
  | M0 =>
    simp only [evalEval_zero,map_zero]
    simpa only [map_zero] using (const (W:=W) 0)
  | MC u d _ _ ih =>
    simp only [evalEval_add,evalEval_C,map_add,show both p q (C d)=sub p d from eval₂_C _ _]
    exact ih.add (hf.poly d)
  | MX u _ ih =>
    simp only [evalEval_mul,evalEval_X,map_mul,show both p q X=q from eval₂_X _ _]
    exact ih.mul hg

end ChartRatio
open ChartRatio
variable {r : ℕ} [Fact r.Prime]
def ok (r : ℕ) [Fact r.Prime] (z : ℍ) := E₄ z ≠ 0 ∧ E₄ (tile r none z) ≠ 0

theorem good (r : ℕ) [Fact r.Prime] : ∀ᶠ z in atImInfty, ok r z := by
  have ht := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
  rw [E_qExpansion_coeff_zero _ ⟨2,rfl⟩] at ht
  exact (ht.eventually_ne one_ne_zero).and
    ((ht.comp (tile_tendsto (r:=r) none)).eventually_ne one_ne_zero)

theorem bot (r : ℕ) [Fact r.Prime] : ChartRatio (ok r) chartFn (cx inverseJ) := by
  refine ⟨Δ,fun z => E₄ z^3,cx (four^3),?_,?_,?_⟩
  · rw [← map_mul,integral,delta_q]
    exact QAt.full (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  · rw [map_pow,four_q,← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    simpa only [ModularForm.coe_pow,Pi.pow_def] using QAt.full (E₄.pow 3)
  intro z hz
  exact ⟨(div_mul_cancel₀ _ (pow_ne_zero _ hz.1)).symm,pow_ne_zero _ hz.1⟩

def dil (r : ℕ) [Fact r.Prime] :=
  PowerSeries.expand r (Fact.out:r.Prime).ne_zero inverseJ

theorem top (r : ℕ) [Fact r.Prime] :
    ChartRatio (ok r) (chartFn ∘ tile r none) (cx (dil r)) := by
  refine ⟨Δ ∘ tile r none,(fun z => E₄ z^3) ∘ tile r none,
    PowerSeries.expand r (Fact.out:r.Prime).ne_zero (cx (four^3)),?_,?_,?_⟩
  · rw [dil,show cx (PowerSeries.expand r _ inverseJ) =
        PowerSeries.expand r (Fact.out:r.Prime).ne_zero (cx inverseJ) from
        PowerSeries.map_expand _ _ _ _,← map_mul,← map_mul,integral,delta_q]
    exact (QAt.full (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).expand
  · rw [map_pow,four_q,← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    simpa only [ModularForm.coe_pow,Pi.pow_def] using (QAt.full (E₄.pow 3)).expand (r:=r)
  intro z hz
  exact ⟨(div_mul_cancel₀ _ (pow_ne_zero _ hz.2)).symm,pow_ne_zero _ hz.2⟩

theorem transfer (r : ℕ) [Fact r.Prime] (H : BP) :
    both (cx inverseJ) (cx (dil r)) H=0 ↔
      ∀ z, ok r z → H.evalEval (chartFn z) (chartFn (tile r none z))=0 :=
  ((bot r).double (top r) H).zero (good r)

theorem dual (r : ℕ) [Fact r.Prime] (H : BP) :
    both (cx (dil r)) (cx inverseJ) H=0 ↔
      ∀ z, ok r z → H.evalEval (chartFn (tile r none z)) (chartFn z)=0 :=
  ((top r).double (bot r) H).zero (good r)

#print axioms transfer
#print axioms dual
end DotsCurve.Center.Receiver.CM.QSeries.Wheel