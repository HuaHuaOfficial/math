import ReciprocalSums.ModularProjectors.GoodCarrier
import Mathlib.NumberTheory.ModularForms.OrderAtInfty

/-! Raw coordinates supplied by polynomials in the two actual j
functions. Keep their full open and cusp data also before resolving
common zeros. These data form a rational subalgebra. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas.Clear
open ReciprocalSums.ModularForms UpperHalfPlane Filter CM.Return.Landing
open scoped MatrixGroups Topology Manifold Classical

variable {N : ℕ} {f g : ℍ → ℂ}

structure Entry (N : ℕ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  periodic : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, f (γ • z)=f z
  slow : ∀ γ : SL(2,ℤ), Slow (fun z => f (γ • z))
  rational : RationalGerm f

lemma plus_jet {u v : ℂ → ℂ} (hu : RJet u) (hv : RJet v) :
    RJet (fun t => u t + v t) := by
  refine ⟨hu.an.add hv.an,fun n => ?_⟩
  obtain ⟨x,hx⟩ := hu.rat n
  obtain ⟨y,hy⟩ := hv.rat n
  exact ⟨x+y,by rw [iteratedDeriv_fun_add hu.an.contDiffAt hv.an.contDiffAt,hx,hy,Rat.cast_add]⟩

lemma plus_rat (hf : RationalGerm f) (hg : RationalGerm g) :
    RationalGerm (fun z => f z + g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hg'⟩ := hg
  refine ⟨_,_,plus_jet (ha.mul hd) (hb.mul hc),hb.mul hd,?_⟩
  filter_upwards [he,hg'] with z hu hv
  rw [hu.2,hv.2]
  exact ⟨mul_ne_zero hu.1 hv.1,by ring⟩

namespace Entry

lemma rat (r : ℚ) : Entry N (fun _ => (r:ℂ)) :=
  ⟨mdifferentiable_const,fun _ _ _ => rfl,fun _ => Slow.const _,RationalGerm.const r⟩

lemma plus (h : Entry N f) (k : Entry N g) : Entry N (f+g) :=
  ⟨h.holo.add k.holo,fun γ he z => by simp only [Pi.add_apply,h.periodic γ he,k.periodic γ he],
   fun γ => (h.slow γ).add (k.slow γ),plus_rat h.rational k.rational⟩

lemma times (h : Entry N f) (k : Entry N g) : Entry N (f*g) :=
  ⟨h.holo.mul k.holo,fun γ he z => by simp only [Pi.mul_apply,h.periodic γ he,k.periodic γ he],
   fun γ => (h.slow γ).mul (k.slow γ),h.rational.mul k.rational⟩

lemma minus (h : Entry N f) : Entry N (-f) := by
  have he : (fun _ : ℍ => ((-1:ℚ):ℂ))*f = -f := by funext z; simp
  rw [←he]; exact (rat _).times h

lemma sub (h : Entry N f) (k : Entry N g) : Entry N (f-g) := by
  rw [sub_eq_add_neg]
  exact h.plus k.minus

lemma pow (h : Entry N f) (n : ℕ) : Entry N (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have he : (1:ℍ→ℂ)=(fun _ => ((1:ℚ):ℂ)) := by funext z; simp
    rw [he];exact rat _
  | succ n ih => rw [pow_succ]; exact ih.times h

lemma rational_pair (hN : 1<N) (P : Pair ℤ) :
    RationalGerm (fun z => iev (second hN) z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [iev,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom]
    simpa only [Rat.cast_intCast] using RationalGerm.const c
  | add p q hp hq =>
    simp only [map_add]; exact plus_rat hp hq
  | mul_X p i hp =>
    simp only [iev,map_mul,MvPolynomial.eval₂Hom_X']
    apply RationalGerm.mul hp
    fin_cases i
    · exact rational_jv
    · exact rational_second hN

theorem genuine (M : Model) (hN : 1<N) (i : Fin 3) :
    Entry N (fun z : ℍ => chart M N z i) := by
  have ev (z : ℍ) : chart M N z i = iev (second hN) z (M i) := by
    rw [chart_val M hN];rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    have ha : A (fun z : ℍ => chart M N z i) z := by
      apply (chart_holo M hN i _ z.im_pos).congr
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw]
    exact UpperHalfPlane.mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ha)
  · intro γ hγ z
    rw [ev,ev,iev,iev,jv_fixed γ z,fixed_second hN γ (mem_level.mpr hγ)]
  · intro γ
    simp_rw [ev]
    exact (iev_regular (M i) hN γ).slow
  · simp_rw [ev]
    exact rational_pair hN _

end Entry
end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas.Clear
end

/-! Give an honest punctured disk formula at every cusp, using
the same (possibly nonminimal) width N. The analytic center is obtained
from a series of finite order, not by assuming a cusp value. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas.Clear
open ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Cusp UpperHalfPlane Filter ModularForm Function.Periodic
open scoped MatrixGroups Topology Manifold Classical
local notation "Δ" => ModularForm.discriminant

variable {N : ℕ} {a b : ℂ} {f : ℍ → ℂ} {X J : ℍ → T} {γ : SL(2,ℤ)}

lemma Entry.shifted (h : Entry N f) (γ : SL(2,ℤ)) :
    Function.Periodic ((fun z : ℍ => f (γ • z)) ∘ ofComplex) ((N:ℝ):ℂ) := by
  intro w
  by_cases hw : 0<w.im
  · have e : ofComplex (w+((N:ℝ):ℂ)) = shift N (ofComplex w) := by
      apply UpperHalfPlane.ext
      rw [coe_shift,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos (by simpa using hw)]
      simp
    simp only [Function.comp_apply,e]
    have he := h.periodic _ (parabolic_level γ N) (γ • ofComplex w)
    rw [mul_smul,inv_smul_smul,mul_smul,tau_action] at he
    exact he
  · rw [Function.comp_apply,Function.comp_apply,ofComplex_apply_eq_of_im_nonpos
      (by simpa using le_of_not_gt hw : (w+((N:ℝ):ℂ)).im ≤ 0) (le_of_not_gt hw)]

variable (γ) in
def slashDisk (n : ℕ) (f : ℍ → ℂ) (z : ℍ) := Δ z ^ n * f (γ • z)

lemma slash_bdd (h : ∀ i, Entry N (fun z => X z i)) (γ : SL(2,ℤ)) :
    ∃ n : ℕ, ∀ i, IsBoundedAtImInfty (slashDisk γ n (fun z => X z i)) := by
  choose d hd using fun i => (h i).slow γ
  let n := Finset.univ.sup d
  refine ⟨n,fun i => ?_⟩
  have he : d i ≤ n := Finset.le_sup (Finset.mem_univ i)
  have hz : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have ht : BoundedAtFilter atImInfty (fun z => Δ z ^ (n-d i)) :=
    (hz.pow _).isBigO_one ℝ
  have hmul : slashDisk γ n (fun z => X z i) =
      (fun z => Δ z ^ (n-d i)) * (fun z => Δ z ^ d i * X (γ • z) i) := by
    funext z
    simp only [slashDisk,Pi.mul_apply,←mul_assoc,←pow_add,Nat.sub_add_cancel he]
  rw [hmul]
  exact BoundedAtFilter.mul ht (hd i)

lemma Entry.disk (h : Entry N f) (hN : 0<N) {n : ℕ}
    (hb : IsBoundedAtImInfty (slashDisk γ n f)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (∀ z : ℍ, g (qParam N z)=Δ z^n*f (γ • z)) ∧
      ((∃ z, f z≠0) → ¬ ∀ᶠ t in 𝓝 (0:ℂ), g t=0) := by
  have hp : Function.Periodic (Δ ∘ ofComplex) ((N:ℝ):ℂ) := by
    have hper := (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL).nsmul N
    simp only [nsmul_eq_mul,Complex.ofReal_one,mul_one] at hper
    rw [Complex.ofReal_natCast]
    exact hper
  have hper : Function.Periodic ((slashDisk γ n f) ∘ ofComplex) ((N:ℝ):ℂ) := by
    intro w
    exact congrArg₂ (· * ·) (congrArg (· ^ n) (hp w)) (h.shifted γ w)
  have hf : MDiff (fun z : ℍ => f (γ • z)) := fun z =>
    UpperHalfPlane.mdifferentiableAt_iff.mpr
      (AnalyticAt.differentiableAt (A.act (z:=z) γ (a_of_diff h.holo _)))
  have ha : MDiff (slashDisk γ n f) := (CuspForm.discriminant.holo'.pow n).mul hf
  have hh : (0:ℝ)<N := by exact_mod_cast hN
  refine ⟨_,analyticAt_cuspFunction_zero hh hper ha hb,
    fun z => UpperHalfPlane.eq_cuspFunction z hh.ne' hper,?_⟩
  rintro ⟨z,hz⟩ he
  refine analyticOrderAt_cuspFunction_ne_top hh hper ha hb ?_ (analyticOrderAt_eq_top.mpr he)
  intro hw
  have H := congrFun hw (γ⁻¹ • z)
  simp only [slashDisk,smul_inv_smul,Pi.zero_apply] at H
  exact mul_ne_zero (pow_ne_zero _ (discriminant_ne_zero _)) hz H

theorem ends (h : ∀ i, Entry N (fun z => X z i)) (hN : 0<N)
    (hx : ∃ z, X z 2 ≠0) (e : Prolong a b N X J) : Ends J := by
  intro γ
  obtain ⟨n,hn⟩ := slash_bdd h γ
  choose g hg eq hnz using fun i => (h i).disk hN (γ:=γ) (hn i)
  let H : ℂ → T := fun t i => g i t
  obtain ⟨G,ha,hu,he⟩ := divide_local (F:=H) (z:=0) hg (hnz 2 hx)
  refine ⟨G,N,hN,ha,hu,?_⟩
  have hh : (0:ℝ)<N := by exact_mod_cast hN
  have ht : Tendsto (fun z : ℍ => qParam N z) atImInfty (𝓝[≠] (0:ℂ)) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have hz := (hg 2).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hnz 2 hx)
  filter_upwards [ht.eventually he,ht.eventually hz] with z hj hk
  have hm : Same (H (qParam N z)) (X (γ • z)) :=
    ⟨_,pow_ne_zero n (discriminant_ne_zero z),fun i => eq i z⟩
  have hv : X (γ • z)≠0 := fun h0 => hk ((zero_iff hm 2).mpr (congrFun h0 2))
  exact chain (e.agrees _ hv) (chain (flip hm) hj)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas.Clear
end
