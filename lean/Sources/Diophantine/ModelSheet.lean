import DotsModelLevel
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.Modular
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Lagrange

/-! Red45.a. Clearing actual poles, including arbitrarily assigned point-values,
for a weight-zero invariant on the full upper half plane. Finite pole clearing
is a consequence of compactness and is not a numerical mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace DotsMod
open UpperHalfPlane ModularForm Polynomial Filter
open scoped MatrixGroups Topology Manifold Classical
local notation "Δ" => ModularForm.discriminant

def A (f : ℍ → ℂ) (z : ℍ) := AnalyticAt ℂ (f ∘ ofComplex) ↑z
def Mer (f : ℍ → ℂ) (z : ℍ) := MeromorphicAt (f ∘ ofComplex) ↑z
structure Regular (f : ℍ → ℂ) : Prop where
  mer : ∀ z, Mer f z
  tail : ∀ᶠ z in atImInfty, A f z
  slow : Slow f

variable {f g : ℍ → ℂ} {z : ℍ}

theorem A.mul (hf : A f z) (hg : A g z) : A (fun w => f w * g w) z :=
  AnalyticAt.mul hf hg

theorem A.event (hf : A f z) : ∀ᶠ w in 𝓝 z, A f w :=
  (continuous_coe.tendsto z).eventually (AnalyticAt.eventually_analyticAt hf)

theorem A.act (γ : SL(2,ℤ)) (hf : A f (γ • z)) :
    A (fun w => f (γ • w)) z := by
  let G (w : ℂ) : ℂ := ↑(γ • ofComplex w)
  have hg : AnalyticAt ℂ G z :=
    UpperHalfPlane.analyticAt_smul (g:=(γ : GL (Fin 2) ℝ)) (by
      change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val
      rw [Matrix.SpecialLinearGroup.det_mapGL,Units.val_one]
      exact zero_lt_one) z
  have hi : AnalyticAt ℂ (f ∘ ofComplex) (G z) := by
    simpa only [G,ofComplex_apply] using (show AnalyticAt ℂ (f ∘ ofComplex) ↑(γ • z) from hf)
  simpa only [G,Function.comp_def,ofComplex_apply,A] using hi.comp hg

theorem Mer.act (γ : SL(2,ℤ)) (hf : Mer f (γ • z)) :
    Mer (fun w => f (γ • w)) z := by
  let G (w : ℂ) : ℂ := ↑(γ • ofComplex w)
  have hg : AnalyticAt ℂ G z :=
    UpperHalfPlane.analyticAt_smul (g:=(γ : GL (Fin 2) ℝ)) (by
      change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val
      rw [Matrix.SpecialLinearGroup.det_mapGL,Units.val_one]
      exact zero_lt_one) z
  have hi : MeromorphicAt (f ∘ ofComplex) (G z) := by
    simpa only [G,ofComplex_apply] using (show MeromorphicAt (f ∘ ofComplex) ↑(γ • z) from hf)
  simpa only [G,Function.comp_def,ofComplex_apply,Mer] using hi.comp_analyticAt hg

theorem a_of_diff (hf : MDiff f) (z : ℍ) : A f z :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

theorem Slow.const (c : ℂ) : Slow (fun _ => c) :=
  ⟨0, by simp only [pow_zero,one_mul]; exact const_boundedAtFilter atImInfty c⟩

private theorem delta_pow (n : ℕ) : BoundedAtFilter atImInfty (fun z => Δ z ^ n) := by
  have hd : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  exact (hd.pow n).isBigO_one ℝ

theorem Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun w => f w * g w) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m,?_⟩
  rw [show (fun z => Δ z ^ (n+m) * (f z * g z)) =
    (fun z => Δ z ^ n * f z) * (fun z => Δ z ^ m * g z) by
      funext z; rw [pow_add,Pi.mul_apply];ring]
  exact BoundedAtFilter.mul hn hm

theorem Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun w => f w + g w) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m,?_⟩
  rw [show (fun z => Δ z ^ (n+m) * (f z + g z)) =
    (fun z => Δ z ^ m) * (fun z => Δ z ^ n * f z) +
    (fun z => Δ z ^ n) * (fun z => Δ z ^ m * g z) by
      funext z; rw [pow_add,Pi.add_apply,Pi.mul_apply,Pi.mul_apply];ring]
  exact BoundedAtFilter.add ((delta_pow m).mul hn) ((delta_pow n).mul hm)

theorem Regular.const (c : ℂ) : Regular (fun _ => c) :=
  ⟨fun z => (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) ↑z).meromorphicAt,
    Eventually.of_forall fun _ => analyticAt_const, Slow.const c⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun w => f w + g w) :=
  ⟨fun z => MeromorphicAt.add (hf.mer z) (hg.mer z),
    (hf.tail.and hg.tail).mono (fun _ h => AnalyticAt.add h.1 h.2),hf.slow.add hg.slow⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun w => f w * g w) :=
  ⟨fun z => MeromorphicAt.mul (hf.mer z) (hg.mer z),
    (hf.tail.and hg.tail).mono (fun _ h => h.1.mul h.2),hf.slow.mul hg.slow⟩

theorem Regular.poly (hf : Regular f) (p : ℂ[X]) : Regular (fun w => p.eval (f w)) := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval_C]; exact Regular.const c
  | add p q h k => simp only [eval_add];exact h.add k
  | monomial n c ih =>
    simp only [pow_succ,eval_mul,eval_X] at ih ⊢
    simpa only [mul_assoc] using ih.mul hf

theorem A.poly (hf : A f z) (p : ℂ[X]) : A (fun w => p.eval (f w)) z := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q h k => simp only [eval_add];exact AnalyticAt.add h k
  | monomial n c ih =>
    simp only [pow_succ,eval_mul,eval_X] at ih ⊢
    simpa only [mul_assoc] using ih.mul hf

theorem regular_jv : Regular jv :=
  ⟨fun z => AnalyticAt.meromorphicAt (a_of_diff jv_holo z),
    Eventually.of_forall (a_of_diff jv_holo),jv_slow⟩

theorem local_kill (hf : Mer f z) :
    ∃ p : ℂ[X], p ≠ 0 ∧ A (fun w => p.eval (jv w) * f w) z := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨(X-C (jv z))^n,pow_ne_zero n (X_sub_C_ne_zero _),?_⟩
  let J := jv ∘ ofComplex
  have hj : AnalyticAt ℂ J ↑z := a_of_diff jv_holo z
  have h := ((hj.dslope ↑z).pow n).mul hn
  have he (w : ℂ) : dslope J ↑z w ^ n * ((w-↑z) ^ n • (f ∘ ofComplex) w) =
      ((X-C (jv z))^n).eval (jv (ofComplex w)) * f (ofComplex w) := by
    rw [eval_pow,eval_sub,eval_X,eval_C,smul_eq_mul,←mul_assoc,←mul_pow,mul_comm (dslope J ↑z w)]
    have hd := sub_smul_dslope J ↑z w
    rw [smul_eq_mul] at hd
    simp only [J,Function.comp_apply,ofComplex_apply] at hd
    simp only [J,hd,Function.comp_apply]
  exact h.congr (Eventually.of_forall he)

theorem clear_poles (hi : Fixed f) (hf : Regular f) :
    ∃ p : ℂ[X], p ≠ 0 ∧ MDiff (fun w => p.eval (jv w) * f w) := by
  choose p hp ha using fun z => local_kill (hf.mer z)
  obtain ⟨t,ht⟩ := (atImInfty_mem {z | A f z}).mp hf.tail
  let U (z : ℍ) := { w | A (fun v => (p z).eval (jv v) * f v) w }
  obtain ⟨s,_,hs⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain t).elim_nhds_subcover U
    (fun z _ => (ha z).event)
  let P := ∏ z ∈ s, p z
  let F (w : ℍ) := P.eval (jv w) * f w
  have hfd (w : ℍ) (hw : w ∈ ModularGroup.fd) : A F w := by
    by_cases h : t ≤ w.im
    · exact ((a_of_diff jv_holo w).poly P).mul (ht w h)
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hs ⟨hw,le_of_not_ge h⟩)
    obtain ⟨hmem,hz'⟩ := Set.mem_iUnion.mp hz
    let Q := ∏ v ∈ s.erase z, p v
    have hQ : P = p z * Q := (Finset.mul_prod_erase s p hmem).symm
    change A (fun v => (p z).eval (jv v) * f v) w at hz'
    have he : F = fun v => Q.eval (jv v) * ((p z).eval (jv v) * f v) := by
      funext v
      change P.eval (jv v) * f v = _
      rw [hQ,eval_mul]
      ring
    rw [he]
    exact ((a_of_diff jv_holo w).poly Q).mul hz'
  refine ⟨P,Finset.prod_ne_zero_iff.mpr (fun z _ => hp z),fun w => ?_⟩
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd w
  have h := A.act γ (hfd _ hγ)
  have he : (fun v => F (γ • v)) = F := by
    funext v
    simp only [F,jv_fixed γ v,hi γ v]
  rw [he] at h
  exact UpperHalfPlane.mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt h)

theorem fraction (hi : Fixed f) (hf : Regular f) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, p.eval (jv z) = q.eval (jv z) * f z := by
  obtain ⟨q,hq,md⟩ := clear_poles hi hf
  obtain ⟨p,hp⟩ := polynomial_of_slow
    (f:=fun w => q.eval (jv w) * f w) (fun γ v => by simp only [jv_fixed γ v,hi γ v])
    md ((regular_jv.poly q).slow.mul hf.slow)
  exact ⟨p,q,hq,fun z => (hp z).symm⟩

end DotsMod
end

#print axioms DotsMod.local_kill
#print axioms DotsMod.clear_poles
#print axioms DotsMod.fraction


/-! Red45.b. Rational combinations of two invariant germs, with actual
nonvanishing certificates on the imaginary tail. Pointwise identities at
interior poles are never used as identities between field inverses. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace DotsMod
open UpperHalfPlane Filter Polynomial ModularForm EisensteinSeries
open scoped Topology Classical

abbrev Pair (R : Type) [CommRing R] := MvPolynomial (Fin 2) R
def ev (b : ℍ → ℂ) (z : ℍ) := MvPolynomial.eval ![jv z, b z]

def Rep (b f : ℍ → ℂ) :=
  ∃ p q : Pair ℂ, ∀ᶠ z in atImInfty, ev b z q ≠ 0 ∧ ev b z p = ev b z q * f z

variable {b f g : ℍ → ℂ}

theorem Rep.congr (hf : Rep b f) (he : f =ᶠ[atImInfty] g) : Rep b g := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨p,q,?_⟩
  filter_upwards [h,he] with z hz hez
  rw [←hez]
  exact hz

theorem Rep.const (b : ℍ → ℂ) (c : ℂ) : Rep b (fun _ => c) := by
  refine ⟨MvPolynomial.C c,1,Eventually.of_forall fun z => ?_⟩
  simp [ev]

theorem rep_j (b : ℍ → ℂ) : Rep b jv := by
  refine ⟨MvPolynomial.X 0,1,Eventually.of_forall fun z => ?_⟩
  simp [ev]

theorem rep_other (b : ℍ → ℂ) : Rep b b := by
  refine ⟨MvPolynomial.X 1,1,Eventually.of_forall fun z => ?_⟩
  simp [ev]

theorem Rep.mul (hf : Rep b f) (hg : Rep b g) : Rep b (fun z => f z * g z) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*r,q*s,?_⟩
  filter_upwards [h,k] with z hz kz
  rw [map_mul,map_mul,hz.2,kz.2]
  exact ⟨mul_ne_zero hz.1 kz.1,by ring⟩

theorem Rep.add (hf : Rep b f) (hg : Rep b g) : Rep b (fun z => f z + g z) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s+r*q,q*s,?_⟩
  filter_upwards [h,k] with z hz kz
  simp only [map_mul,map_add,hz.2,kz.2]
  exact ⟨mul_ne_zero hz.1 kz.1,by ring⟩

theorem Rep.cancel (hf : Rep b f) (hg : Rep b g) (hn : ∀ᶠ z in atImInfty, g z ≠ 0)
    {h : ℍ → ℂ} (he : ∀ᶠ z in atImInfty, f z = g z * h z) : Rep b h := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨r,s,hr⟩ := hg
  refine ⟨p*s,r*q,?_⟩
  filter_upwards [hp,hr,hn,he] with z hz kz ne ze
  simp only [map_mul,hz.2,kz.2,ze]
  exact ⟨mul_ne_zero (mul_ne_zero kz.1 ne) hz.1,by ring⟩

theorem Rep.poly (hf : Rep b f) (p : ℂ[X]) : Rep b (fun w => p.eval (f w)) := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval_C]; exact Rep.const b c
  | add p q h k => simp only [eval_add];exact h.add k
  | monomial n c ih =>
    simp only [pow_succ,eval_mul,eval_X] at ih ⊢
    simpa only [mul_assoc] using ih.mul hf

theorem Rep.sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (h : ∀ i ∈ s, Rep b (F i)) :
    Rep b (fun z => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Rep.const b 0
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem jv_avoids (c : ℂ) : ∀ᶠ z in atImInfty, jv z ≠ c := by
  have he : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hd : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have ht : Tendsto (fun z => E₄ z ^ 3 - c * discriminant z) atImInfty (𝓝 1) := by
    simpa using (he.pow 3).sub (hd.const_mul c)
  filter_upwards [ht.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
  exact fun h => hz (sub_eq_zero.mpr ((div_eq_iff (discriminant_ne_zero z)).mp h))

theorem jv_nonzero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in atImInfty, p.eval (jv z) ≠ 0 := by
  have h : ∀ᶠ z in atImInfty, ∀ a ∈ p.roots.toFinset, jv z ≠ a :=
    (eventually_all_finset _).mpr (fun a _ => jv_avoids a)
  filter_upwards [h] with z hz
  intro he
  exact hz _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)) rfl

theorem Rep.of_fixed (b : ℍ → ℂ) (hi : Fixed f) (hf : Regular f) : Rep b f := by
  obtain ⟨p,q,hq,hpq⟩ := fraction hi hf
  exact ((rep_j b).poly p).cancel ((rep_j b).poly q) (jv_nonzero hq) (Eventually.of_forall hpq)

end DotsMod
end
#print axioms DotsMod.jv_nonzero
#print axioms DotsMod.Rep.of_fixed


/-! Red45.c. Resolve one sheet of a finite orbit by nodal interpolation.
Only the distinguished sheet needs to separate on the tail; the other
values are allowed to coincide. The interpolation below is a polynomial
identity, not a sampling argument. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsMod
open UpperHalfPlane Polynomial Filter Finset
open scoped MatrixGroups Classical

theorem Regular.sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Regular (F i)) : Regular (fun z => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Regular.const 0
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem Regular.prod {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Regular (F i)) : Regular (fun z => ∏ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Regular.const 1
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem Regular.diff {f : ℍ → ℂ} (hf : Regular f) (c : ℂ) :
    Regular (fun z => c-f z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (Regular.const c).add ((Regular.const (-1)).mul hf)

variable {ι : Type*} [Fintype ι]
def orb (t F : ι → ℍ → ℂ) (z : ℍ) : ℂ[X] :=
  ∑ i, C (F i z) * Lagrange.nodal (univ.erase i) (fun j => t j z)

theorem orbit_eval (t F : ι → ℍ → ℂ) (z : ℍ) (c : ℂ) :
    (orb t F z).eval c = ∑ i, F i z * ∏ k ∈ univ.erase i, (c - t k z) := by
  simp only [orb,eval_finsetSum,eval_mul,eval_C,Lagrange.eval_nodal]

theorem orbit_lt (t F : ι → ℍ → ℂ) (z : ℍ) :
    (orb t F z).degree < (univ : Finset ι).card := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Nat.cast_withBot,Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  by_cases h : F i z = 0
  · rw [h,map_zero,zero_mul,degree_zero]
    exact WithBot.bot_lt_coe _
  rw [degree_C_mul h,Lagrange.degree_nodal,Nat.cast_withBot,WithBot.coe_lt_coe]
  exact card_erase_lt_of_mem hi

theorem orbit_value (t F : ι → ℍ → ℂ) (z : ℍ) (e : ι) :
    (orb t F z).eval (t e z) = F e z * ∏ i ∈ univ.erase e, (t e z - t i z) := by
  rw [orbit_eval,sum_eq_single e]
  · intro i _ hi
    have he : e ∈ (univ : Finset ι).erase i := by simp [Ne.symm hi]
    rw [Finset.prod_eq_zero he (show t e z - t e z = 0 from sub_self _),mul_zero]
  · intro he
    exact (he (mem_univ _)).elim

theorem orbit_regular {t F : ι → ℍ → ℂ} (ht : ∀ i, Regular (t i)) (hF : ∀ i, Regular (F i))
    (c : ℂ) : Regular (fun z => (orb t F z).eval c) := by
  simp only [orbit_eval]
  exact Regular.sum univ (F:=fun i z => F i z * ∏ k ∈ univ.erase i, (c-t k z))
    (fun i _ => (hF i).mul (Regular.prod _ (F:=fun k z => c-t k z)
      (fun k _ => (ht k).diff c)))

def Permutes (t F : ι → ℍ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ), ∃ π : Equiv.Perm ι,
    (∀ i z, t i (γ • z) = t (π i) z) ∧ (∀ i z, F i (γ • z) = F (π i) z)

theorem orbit_fixed {t F : ι → ℍ → ℂ} (h : Permutes t F) (c : ℂ) :
    Fixed (fun z => (orb t F z).eval c) := by
  intro γ z
  obtain ⟨π,ht,hF⟩ := h γ
  simp only [orbit_eval]
  apply Finset.sum_equiv π (by simp)
  intro i _
  rw [hF]
  congr 1
  apply Finset.prod_equiv π (by simp)
  intro k _
  rw [ht]

theorem orbit_rep {t F : ι → ℍ → ℂ} (ht : ∀ i, Regular (t i)) (hF : ∀ i, Regular (F i))
    (h : Permutes t F) (b : ℍ → ℂ) :
    Rep b (fun z => (orb t F z).eval (b z)) := by
  let v (i : ι) := ((Fintype.equivFin ι i).val:ℂ)
  have hv : Set.InjOn v (↑(univ : Finset ι) : Set ι) := by
    intro i _ j _ hij
    exact (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (R:=ℂ) hij))
  let E (i : ι) (z : ℍ) := (orb t F z).eval (v i)
  let B := Lagrange.basis univ v
  have hs := Rep.sum (b:=b) univ (F:=fun i z => E i z * (B i).eval (b z))
    (fun i _ => (Rep.of_fixed b (orbit_fixed h (v i)) (orbit_regular ht hF (v i))).mul
      ((rep_other b).poly (B i)))
  apply hs.congr
  refine Eventually.of_forall fun z => ?_
  have he := congrArg (Polynomial.eval (b z)) (Lagrange.eq_interpolate hv (orbit_lt t F z))
  simpa only [E,B,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] using he.symm

theorem sheet {t F : ι → ℍ → ℂ} (ht : ∀ i, Regular (t i)) (hF : ∀ i, Regular (F i))
    (h : Permutes t F) (e : ι)
    (hne : ∀ i, i ≠ e → ∀ᶠ z in atImInfty, t e z ≠ t i z) :
    Rep (t e) (F e) := by
  let O (_ : ι) (_ : ℍ) : ℂ := 1
  have hO : Permutes t O := by
    intro γ
    obtain ⟨π,hh,_⟩ := h γ
    exact ⟨π,hh,fun _ _ => rfl⟩
  apply (orbit_rep ht hF h (t e)).cancel (orbit_rep ht (fun _ => Regular.const 1) hO (t e))
  · have hi : ∀ᶠ z in atImInfty, ∀ i ∈ univ.erase e, t e z ≠ t i z :=
      (eventually_all_finset _).mpr (fun i hi => hne i (mem_erase.mp hi).1)
    filter_upwards [hi] with z hz
    rw [orbit_value,one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hz i hi)
  · refine Eventually.of_forall fun z => ?_
    rw [orbit_value,orbit_value,one_mul,mul_comm]

end DotsMod
end
#print axioms DotsMod.orbit_rep
#print axioms DotsMod.sheet
