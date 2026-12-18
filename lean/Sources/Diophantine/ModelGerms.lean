import DotsModelTriangle
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order

/-! Red47. Both actual j-coordinates are quotients of analytic functions
of the same q-parameter with rational Taylor coefficients. The differential
form of the coefficient condition matches the supplied X,Y germs. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace DotsMod
open UpperHalfPlane Filter ModularForm EisensteinSeries ArithmeticFunction
open scoped Topology ArithmeticFunction.sigma Classical

structure RJet (f : ℂ → ℂ) : Prop where
  an : AnalyticAt ℂ f 0
  rat : ∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n f 0 = (r:ℂ)

variable {f g : ℂ → ℂ}

theorem RJet.const (r : ℚ) : RJet (fun _ => (r:ℂ)) := by
  refine ⟨analyticAt_const,fun n => ⟨if n=0 then r else 0,?_⟩⟩
  rw [iteratedDeriv_const]
  split <;> simp

theorem RJet.one : RJet (fun _ => (1:ℂ)) := by simpa using RJet.const 1

theorem RJet.var : RJet (fun z => z) := by
  refine ⟨analyticAt_id,fun n => ⟨if n=1 then 1 else 0,?_⟩⟩
  rw [iteratedDeriv_fun_id]
  by_cases h : n = 0
  · simp [h]
  by_cases h1 : n = 1 <;> simp [h,h1]

theorem RJet.mul (hf : RJet f) (hg : RJet g) : RJet (fun z => f z * g z) := by
  refine ⟨hf.an.mul hg.an,fun n => ?_⟩
  choose a ha using hf.rat
  choose b hb using hg.rat
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i:ℚ) * a i * b (n-i),?_⟩
  rw [iteratedDeriv_fun_mul hf.an.contDiffAt hg.an.contDiffAt]
  simp only [ha,hb]
  push_cast; rfl

theorem RJet.sub (hf : RJet f) (hg : RJet g) : RJet (fun z => f z - g z) := by
  refine ⟨hf.an.sub hg.an,fun n => ?_⟩
  obtain ⟨a,ha⟩ := hf.rat n
  obtain ⟨b,hb⟩ := hg.rat n
  exact ⟨a-b,by rw [iteratedDeriv_fun_sub hf.an.contDiffAt hg.an.contDiffAt,ha,hb,Rat.cast_sub]⟩

theorem RJet.pow (hf : RJet f) (n : ℕ) : RJet (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using RJet.one
  | succ n ih => simp only [pow_succ];exact ih.mul hf

theorem RJet.comp (hf : RJet f) (hg : RJet g) (hz : g 0=0) : RJet (f ∘ g) := by
  have h : AnalyticAt ℂ f (g 0) := hz.symm ▸ hf.an
  refine ⟨h.comp hg.an,fun n => ?_⟩
  choose a ha using hf.rat
  choose b hb using hg.rat
  refine ⟨∑ c : OrderedFinpartition n, a c.length * ∏ j, b (c.partSize j),?_⟩
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (i:=n) (n:=n) h.contDiffAt hg.an.contDiffAt
    (le_refl _)]
  simp only [hz,ha,hb]
  push_cast; rfl

theorem jet_E {k : ℕ} (hk : 3 ≤ k) (hke : Even k) :
    RJet (cuspFunction 1 (E hk)) := by
  refine ⟨ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL,
    fun n => ?_⟩
  have h := EisensteinSeries.E_qExpansion_coeff hk hke n
  rw [UpperHalfPlane.qExpansion_coeff] at h
  let c : ℚ := if n=0 then 1 else -(2*k/bernoulli k:ℚ) * (σ (k-1) n)
  have hc : ((n.factorial:ℂ)⁻¹ * iteratedDeriv n (cuspFunction 1 (E hk)) 0) = (c:ℂ) := by
    rw [h]
    dsimp only [c]
    split <;> push_cast <;> rfl
  refine ⟨(n.factorial:ℚ)*c,?_⟩
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Rat.cast_mul,Rat.cast_natCast,←hc,mul_inv_cancel_left₀ hn]

def RationalGerm (F : ℍ → ℂ) : Prop :=
  ∃ a b : ℂ → ℂ, RJet a ∧ RJet b ∧
    ∀ᶠ z in atImInfty, b (qq z) ≠ 0 ∧ a (qq z) = b (qq z) * F z

variable {F G : ℍ → ℂ}

theorem RationalGerm.const (c : ℚ) : RationalGerm (fun _ => (c:ℂ)) :=
  ⟨_,_,RJet.const c,RJet.one,Eventually.of_forall fun _ => ⟨one_ne_zero,(one_mul _).symm⟩⟩

theorem RationalGerm.one : RationalGerm (fun _ => (1:ℂ)) := by
  simpa using RationalGerm.const 1

theorem RationalGerm.mul (hf : RationalGerm F) (hg : RationalGerm G) :
    RationalGerm (fun z => F z * G z) := by
  obtain ⟨a,b,ha,hb,ab⟩ := hf
  obtain ⟨c,d,hc,hd,cd⟩ := hg
  refine ⟨_,_,ha.mul hc,hb.mul hd,?_⟩
  filter_upwards [ab,cd] with z hu hv
  rw [hu.2,hv.2]
  exact ⟨mul_ne_zero hu.1 hv.1,by ring⟩

theorem RationalGerm.pow (hf : RationalGerm F) (n : ℕ) :
    RationalGerm (fun z => F z ^ n) := by
  induction n with
  | zero => simpa using RationalGerm.one
  | succ n ih => simp only [pow_succ];exact ih.mul hf

theorem RationalGerm.prod {ι : Type*} (s : Finset ι) (u : ι → ℍ → ℂ)
    (hu : ∀ i ∈ s, RationalGerm (u i)) : RationalGerm (fun z => ∏ i ∈ s,u i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact RationalGerm.one
  | @insert i s h ih =>
    rw [Finset.forall_mem_insert] at hu
    simp only [Finset.prod_insert h]
    exact hu.1.mul (ih hu.2)

theorem RationalGerm.of_mask (d : ℕ) (ha : AnalyticAt ℂ f 0)
    (hr : ∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n f 0=(r:ℂ))
    (he : ∀ᶠ z in atImInfty, qq z ^ d * F z = f (qq z)) : RationalGerm F :=
  ⟨_,_,⟨ha,hr⟩,RJet.var.pow d,he.mono fun z h => ⟨pow_ne_zero d (qq_ne z),h.symm⟩⟩

theorem rational_jv : RationalGerm jv := by
  let a := cuspFunction 1 E₄
  let b := cuspFunction 1 E₆
  have h4 : RJet a := jet_E (k:=4) (by norm_num) (by decide)
  have h6 : RJet b := jet_E (k:=6) (by norm_num) (by decide)
  have hk := ((h4.pow 3).sub (h6.pow 2)).mul (RJet.const ((1728:ℚ)⁻¹))
  refine ⟨_,_,h4.pow 3,hk,Eventually.of_forall fun z => ?_⟩
  have ha : a (qq z) = E₄ z :=
    SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  have hb : b (qq z) = E₆ z :=
    SlashInvariantFormClass.eq_cuspFunction E₆ z one_mem_strictPeriods_SL one_ne_zero
  have he : (a (qq z)^3-b (qq z)^2) * (((1728:ℚ)⁻¹:ℚ):ℂ) = discriminant z := by
    rw [ha,hb,discriminant_eq_E₄_cube_sub_E₆_sq,div_eq_mul_inv]
    norm_num
  simp only [he]
  rw [ha,jv,mul_div_cancel₀ _ (discriminant_ne_zero z)]
  exact ⟨discriminant_ne_zero z,rfl⟩

theorem rational_second {N : ℕ} (hN : 1<N) : RationalGerm (second hN) := by
  obtain ⟨a,b,ha,hb,he⟩ := rational_jv
  have hzero : (0:ℂ)^N=0 := zero_pow (by omega)
  have ht : Tendsto (mulN hN) atImInfty atImInfty := by
    rw [atImInfty,tendsto_comap_iff]
    change Tendsto (fun z : ℍ => ((N:ℂ)*z).im) _ _
    simp only [←Complex.ofReal_natCast,Complex.im_ofReal_mul,coe_im]
    exact (tendsto_const_mul_atTop_of_pos
      (by exact_mod_cast (show 0<N by omega) : (0:ℝ)<N)).mpr tendsto_comap
  refine ⟨_,_,ha.comp (RJet.var.pow N) hzero,hb.comp (RJet.var.pow N) hzero,?_⟩
  filter_upwards [ht.eventually he] with z hz
  have hE : qq (mulN hN z) = qq z ^ N := by
    unfold qq Function.Periodic.qParam
    rw [←Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_one,div_one]
    change _ * ((N:ℂ)*z) = _
    ring
  rw [hE] at hz
  exact hz

end DotsMod
#print axioms DotsMod.RJet.comp
#print axioms DotsMod.rational_jv
#print axioms DotsMod.rational_second
