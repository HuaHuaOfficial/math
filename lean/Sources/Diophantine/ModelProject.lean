import DotsModelGerms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Red48. Project a finite system of coefficient identities to the rationals.
The algebraic functional is applied to individual derivatives only, never to
the values of a convergent infinite series. A nonzero denominator derivative
is retained; clear all finite coefficient denominators by a single integer. -/
set_option autoImplicit false
noncomputable section
namespace DotsMod
open Filter UpperHalfPlane
open scoped Topology Classical

theorem qlim : Tendsto qq atImInfty (𝓝[≠] (0:ℂ)) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty zero_lt_one,
    Eventually.of_forall fun z => qq_ne z⟩

variable {f g : ℂ → ℂ}

theorem jet_ne (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in atImInfty, f (qq z) ≠ 0) :
    ∃ n : ℕ, iteratedDeriv n f 0 ≠ 0 := by
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    intro he
    have h0 := (qlim.mono_right nhdsWithin_le_nhds).eventually (analyticOrderAt_eq_top.mp he)
    obtain ⟨z,hz,hn⟩ := (h0.and h).exists
    exact hn hz
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hfin
  exact ⟨n,((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hn.symm).2⟩

theorem ne_tail (hf : AnalyticAt ℂ f 0) {n : ℕ} (hn : iteratedDeriv n f 0 ≠ 0) :
    ∀ᶠ z in atImInfty, f (qq z) ≠ 0 := by
  refine qlim.eventually (hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_)
  intro he
  have hh : f =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := he
  apply hn
  rw [hh.iteratedDeriv_eq n]
  simp

theorem same_tail (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    (∀ᶠ z in atImInfty, f (qq z) = g (qq z)) ↔
    (∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n g 0) := by
  constructor
  · intro he
    rcases hf.eventually_eq_or_eventually_ne hg with h | h
    · exact fun n => Filter.EventuallyEq.iteratedDeriv_eq n h
    · obtain ⟨_,h₁,h₂⟩ := (he.and (qlim.eventually h)).exists
      exact False.elim (h₂ h₁)
  · intro he
    have htop : analyticOrderAt (fun z => f z - g z) 0 = ⊤ := by
      by_contra hn
      obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hn
      apply ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.sub hg)).mp hn.symm).2
      rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,he n,sub_self]
    exact ((qlim.mono_right nhdsWithin_le_nhds).eventually
      (analyticOrderAt_eq_top.mp htop)).mono fun _ h => sub_eq_zero.mp h

variable {ι : Type*} {s : Finset ι} {u v : ι → ℂ → ℂ}

def comb (s : Finset ι) (c : ι → ℂ) (u : ι → ℂ → ℂ) (t : ℂ) : ℂ :=
  ∑ i ∈ s, c i * u i t

theorem comb_an (c : ι → ℂ) (hu : ∀ i ∈ s, RJet (u i)) :
    AnalyticAt ℂ (comb s c u) 0 :=
  Finset.analyticAt_fun_sum (f:=fun i t => c i * u i t) s
    (fun i hi => analyticAt_const.mul (hu i hi).an)

theorem comb_coeff (c : ι → ℂ) (hu : ∀ i ∈ s, RJet (u i)) (n : ℕ) :
    iteratedDeriv n (comb s c u) 0 = ∑ i ∈ s, c i * iteratedDeriv n (u i) 0 := by
  unfold comb
  rw [iteratedDeriv_fun_sum (I:=s) (f:=fun i t => c i * u i t)
    (fun i hi => (analyticAt_const.mul (hu i hi).an).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem project_coeff (η : ℂ →ₗ[ℚ] ℚ) (c : ι → ℂ) (p : ι → ℤ)
    (hp : ∀ i ∈ s, η (c i) = (p i:ℚ)) (hu : ∀ i ∈ s, RJet (u i)) (n : ℕ) :
    iteratedDeriv n (comb s (fun i => (p i:ℂ)) u) 0 =
      (η (iteratedDeriv n (comb s c u) 0) : ℂ) := by
  rw [comb_coeff _ hu,comb_coeff _ hu,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨r,hr⟩ := (hu i hi).rat n
  have hm : η (c i * (r:ℂ)) = r * η (c i) := by
    rw [mul_comm]
    simpa [Algebra.smul_def] using η.map_smul r (c i)
  rw [hr,hm,hp i hi,Rat.cast_mul,Rat.cast_intCast,mul_comm]

theorem clear_coeff (s : Finset ι) (p q : ι → ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∃ (η : ℂ →ₗ[ℚ] ℚ) (P Q : ι → ℤ),
      η d ≠ 0 ∧ (∀ i ∈ s, η (p i) = (P i:ℚ)) ∧ (∀ i ∈ s, η (q i) = (Q i:ℚ)) := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hd
  let D : ℕ := ∏ i ∈ s, (φ (p i)).den * (φ (q i)).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    mul_ne_zero (Rat.den_ne_zero _) (Rat.den_ne_zero _)
  let η : ℂ →ₗ[ℚ] ℚ := (D:ℚ) • φ
  have one (a : ℂ) (ha : (φ a).den ∣ D) : ∃ r : ℤ, η a = (r:ℚ) := by
    obtain ⟨k,hk⟩ := ha
    refine ⟨(k:ℤ) * (φ a).num,?_⟩
    change (D:ℚ) * φ a = _
    rw [hk,Nat.cast_mul,mul_comm _ (k:ℚ),mul_assoc,Rat.den_mul_eq_num]
    simp only [Int.cast_mul,Int.cast_natCast]
  have hp : ∀ i ∈ s, ∃ r : ℤ, η (p i) = (r:ℚ) := fun i h =>
    one _ ((dvd_mul_right (φ (p i)).den (φ (q i)).den).trans (Finset.dvd_prod_of_mem (fun j => (φ (p j)).den * (φ (q j)).den) h))
  have hq : ∀ i ∈ s, ∃ r : ℤ, η (q i) = (r:ℚ) := fun i h =>
    one _ ((dvd_mul_left (φ (q i)).den (φ (p i)).den).trans (Finset.dvd_prod_of_mem (fun j => (φ (p j)).den * (φ (q j)).den) h))
  choose! P hP using hp
  choose! Q hQ using hq
  refine ⟨η,P,Q,?_,hP,hQ⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hD : (D:ℚ) ≠ 0) hφ

theorem project_jet (p q : ι → ℂ) {w : ι → ℂ → ℂ} (hu : ∀ i ∈ s, RJet (u i))
    (hv : ∀ i ∈ s, RJet (v i)) (hw : ∀ i ∈ s, RJet (w i))
    (he : ∀ᶠ z in atImInfty, comb s p u (qq z) = comb s q v (qq z))
    (hn : ∀ᶠ z in atImInfty, comb s q w (qq z) ≠ 0) :
    ∃ P Q : ι → ℤ, ∀ᶠ z in atImInfty,
      comb s (fun i => (Q i:ℂ)) w (qq z) ≠ 0 ∧
      comb s (fun i => (P i:ℂ)) u (qq z) = comb s (fun i => (Q i:ℂ)) v (qq z) := by
  obtain ⟨n,h⟩ := jet_ne (comb_an _ hw) hn
  obtain ⟨η,P,Q,hd,hP,hQ⟩ := clear_coeff s p q h
  refine ⟨P,Q,Eventually.and (ne_tail (comb_an _ hw) (n:=n) ?_)
    ((same_tail (comb_an _ hu) (comb_an _ hv)).mpr ?_)⟩
  · rw [project_coeff η q Q hQ hw]
    exact Rat.cast_ne_zero.mpr hd
  · intro m
    rw [project_coeff η p P hP hu,project_coeff η q Q hQ hv,
      (same_tail (comb_an _ hu) (comb_an _ hv)).mp he m]

end DotsMod
#print axioms DotsMod.clear_coeff
#print axioms DotsMod.project_jet
