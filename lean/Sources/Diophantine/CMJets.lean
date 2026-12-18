import DotsCMGerm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! CP322. No transcendence assertion is needed for the Laurent expansion:
the cubic and the invariant differential form a triangular recurrence of
determinant proportional to n+1 at every positive Taylor degree n. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Filter Topology Finset
open scoped Classical

private def RatJet (z : ℂ) := ∃ r : ℚ, z = (r:ℂ)

private theorem RatJet.zero : RatJet 0 := ⟨0, by simp⟩
private theorem RatJet.nat (n : ℕ) : RatJet n := ⟨n, by simp⟩
private theorem RatJet.sub {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z-w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p-q,by simp⟩
private theorem RatJet.mul {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z*w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p*q,by simp⟩
private theorem RatJet.add {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z+w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p+q,by simp⟩
private theorem RatJet.sum {s : Finset ℕ} {f : ℕ → ℂ} (h : ∀ i ∈ s, RatJet (f i)) :
    RatJet (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact RatJet.zero
  | @insert k s hn ih =>
    rw [sum_insert hn]
    exact (h k (mem_insert_self k s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private structure Jet (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : Prop where
  ana : AnalyticAt ℂ f 0
  prev : ∀ i : ℕ, i<n → RatJet (iteratedDeriv i f 0)
  top : RatJet (iteratedDeriv n f 0-z)

private theorem Jet.sub {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) : Jet n (fun z => f z-g z) (x-y) := by
  refine ⟨hf.ana.sub hg.ana,?_,?_⟩
  · intro i hi
    rw [iteratedDeriv_fun_sub hf.ana.contDiffAt hg.ana.contDiffAt]
    exact (hf.prev i hi).sub (hg.prev i hi)
  rw [iteratedDeriv_fun_sub hf.ana.contDiffAt hg.ana.contDiffAt,
    sub_sub_sub_comm]
  exact hf.top.sub hg.top

private theorem Jet.scale {n : ℕ} {f : ℂ → ℂ} {x c : ℂ}
    (hf : Jet n f x) (hc : RatJet c) : Jet n (fun z => c*f z) (c*x) := by
  refine ⟨analyticAt_const.mul hf.ana,?_,?_⟩
  · intro i hi
    rw [iteratedDeriv_const_mul_field]
    exact hc.mul (hf.prev i hi)
  rw [iteratedDeriv_const_mul_field,←mul_sub]
  exact hc.mul hf.top

private theorem Jet.mul {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) (hn : 0<n) :
    Jet n (fun z => f z*g z) (x*g 0+f 0*y) := by
  refine ⟨hf.ana.mul hg.ana,?_,?_⟩
  · intro k hk
    rw [iteratedDeriv_fun_mul hf.ana.contDiffAt hg.ana.contDiffAt]
    exact RatJet.sum fun i hi => ((RatJet.nat _).mul
      (hf.prev i (by have := mem_range.mp hi;omega))).mul
        (hg.prev (k-i) (by omega))
  rw [iteratedDeriv_fun_mul hf.ana.contDiffAt hg.ana.contDiffAt,sum_range_succ]
  let r := fun i : ℕ =>
    n.choose i * iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0
  have h0 : 0∈range n := mem_range.mpr hn
  have hu : RatJet (∑ i ∈ (range n).erase 0, r i) := by
    refine RatJet.sum (fun i hi => ?_)
    obtain ⟨hx,hy⟩ := mem_erase.mp hi
    exact ((RatJet.nat _).mul
      (hf.prev i (mem_range.mp hy))).mul (hg.prev (n-i) (by omega))
  change RatJet ((∑ i∈range n, r i)+r n - _)
  rw [←sum_erase_add _ r h0]
  have hft : RatJet (f 0) := by simpa using hf.prev 0 hn
  have hgt : RatJet (g 0) := by simpa using hg.prev 0 hn
  rw [show r n=iteratedDeriv n f 0*g 0 by simp [r],
    show r 0=f 0*iteratedDeriv n g 0 by simp [r]]
  convert hu.add ((hf.top.mul hgt).add (hft.mul hg.top)) using 1
  ring

private theorem euler_jet_id {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun t => t*deriv f t) 0 = (n:ℂ)*iteratedDeriv n f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_fun_mul
      (f:=fun t : ℂ => t) contDiffAt_id hf.deriv.contDiffAt,sum_eq_single 1]
    · rw [iteratedDeriv_fun_id_zero,Nat.succ_sub_one, Nat.choose_one_right,
        iteratedDeriv_succ' (n:=n)]
      simp
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero,hi]
    · exact fun h => (h (by simp)).elim

private theorem Jet.euler {n : ℕ} {f : ℂ → ℂ} {x : ℂ}
    (hf : Jet n f x) :
    Jet n (fun t => t * deriv f t) ((n:ℂ)*x) := by
  refine ⟨analyticAt_id.mul hf.ana.deriv,?_,?_⟩
  · intro i hi
    rw [euler_jet_id hf.ana]
    exact (RatJet.nat i).mul (hf.prev i hi)
  rw [euler_jet_id hf.ana,←mul_sub]
  exact (RatJet.nat n).mul hf.top

private theorem Jet.same {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) (he : f =ᶠ[𝓝 (0:ℂ)] g) :
    RatJet (x-y) := by
  have eh := he.iteratedDeriv_eq n
  have h := hg.top.sub hf.top
  rw [eh] at h
  convert h using 1
  ring

private theorem Jet.nil {n : ℕ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ i : ℕ, RatJet (iteratedDeriv i f 0)) : Jet n f 0 :=
  ⟨hf,fun i _ => h i,by rw [sub_zero];exact h n⟩

private theorem Jet.square (n : ℕ) : Jet n (fun t : ℂ => t^2) 0 := by
  refine Jet.nil (analyticAt_id.pow 2) ?_
  intro i
  rw [iteratedDeriv_fun_pow_zero]
  split
  · exact RatJet.nat _
  · exact RatJet.zero

variable {L : PeriodPair} {a d : ℂ} (D : DotsCM.Analytic.Mark L a d)
    {m : ℚ} {N : ℕ} {b : ℕ → ℤ} {δ : ℚ}

theorem eichler_taylor (m : ℚ) (hb : Allow N b) (n : ℕ) :
    iteratedDeriv n (eichlerDisk m N b) 0=coeff m N b n * (n.factorial:ℂ) := by
  have h1 : HasFPowerSeriesOnBall (eichlerDisk m N b)
      (.ofScalars ℂ (coeff m N b)) 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul,norm_pow] using
        (absolutely m hb (t:=((r:ℝ):ℂ)) (by simpa using hr)).norm
    · simp
    · intro y hy
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
      simpa [eichlerDisk,mul_comm] using (absolutely m hb hy).hasSum
  have h2 := (disk_analytic m hb (t:=0) (by simp)).hasFPowerSeriesAt
  have he : coeff m N b n=iteratedDeriv n (eichlerDisk m N b) 0/(n.factorial:ℂ) := by
    simpa using congr(FormalMultilinearSeries.coeff
      $(h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2) n)
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial:ℂ)≠0)).mp he).symm

private theorem Jet.euler_deriv (m : ℚ) (hb : Allow N b) (n : ℕ) :
    Jet n (deriv (eichlerDisk m N b)) 0 := by
  refine Jet.nil (disk_analytic m hb (t:=0) (by simp)).deriv ?_
  intro i
  rw [←iteratedDeriv_succ',eichler_taylor m hb,coeff]
  exact ⟨(a m N b (i+1):ℚ) / ((i+1:ℕ):ℚ) * ((i+1).factorial:ℚ),by push_cast;rfl⟩

private theorem solve_linear {n : ℕ} {δ : ℚ} (hd : δ≠0) {x y : ℂ}
    (h₁ : RatJet (y*(-1/(δ:ℂ)^3) + (-1/(δ:ℂ)^3)*y -
      ((x*(1/(δ:ℂ)^2)+(1/(δ:ℂ)^2)*x)*(1/(δ:ℂ)^2) +
       1/(δ:ℂ)^2*(1/(δ:ℂ)^2)*x)))
    (h₂ : RatJet ((n:ℂ)*x - 2*x - 2*(δ:ℂ)*y)) :
    RatJet x ∧ RatJet y := by
  obtain ⟨r,hr⟩ := h₁
  obtain ⟨s,hs⟩ := h₂
  have hδ : (δ:ℂ)≠0 := by exact_mod_cast hd
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast (by omega : n+1≠0)
  have h₃ : -2*δ*y - 3*x=(δ:ℂ)^4*r := by
    rw [←hr]
    field_simp
    ring
  let t := (s - δ^4*r) / ((n:ℚ)+1)
  have ht : x=(t:ℂ) := by
    unfold t
    push_cast
    rw [eq_div_iff hn]
    linear_combination hs - h₃
  refine ⟨⟨t, ht⟩,⟨(((n:ℚ)-2)*t - s)/(2*δ),?_⟩⟩
  push_cast
  rw [eq_div_iff (mul_ne_zero (by norm_num) hδ),←ht]
  linear_combination -hs

theorem cusp_jets (hm : WP.lam L a d=(m:ℂ)) (hb : Allow N b) (hd : δ≠0)
    (n : ℕ) :
    (∃ r : ℚ, iteratedDeriv n (Xreg D m N b δ) 0 = (r:ℂ)) ∧
    (∃ s : ℚ, iteratedDeriv n (Yreg D m N b δ) 0 = (s:ℂ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · exact ⟨⟨1/δ^2,by simp [X_zero D m hb]⟩,⟨-1/δ^3,by simp [Y_zero D m hb]⟩⟩
    let X := Xreg D m N b δ
    let Y := Yreg D m N b δ
    let x := iteratedDeriv n X 0
    let y := iteratedDeriv n Y 0
    have hn' := Nat.pos_of_ne_zero hn
    have hx : Jet n X x :=
      ⟨X_analytic D m hb hd,fun i hi => (ih i hi).1,by change RatJet (x-x);rw [sub_self];exact RatJet.zero⟩
    have hy : Jet n Y y :=
      ⟨Y_analytic D m hb hd,fun i hi => (ih i hi).2,by change RatJet (y-y);rw [sub_self];exact RatJet.zero⟩
    have hx0 : X 0=1/(δ:ℂ)^2 := X_zero D m hb δ
    have hy0 : Y 0= -1/(δ:ℂ)^3 := Y_zero D m hb δ
    have hsys := cusp_system D hm hb hd
    have ht := Jet.square n
    have hmu : RatJet (m:ℂ) := ⟨m,rfl⟩
    have h₂ : RatJet (2:ℂ) := ⟨2,by simp⟩
    have hδ : RatJet (δ:ℂ) := ⟨δ,rfl⟩
    have hq := (hy.mul hy hn').same
      ((hx.mul (hx.sub ht) hn').mul (hx.sub (ht.scale hmu)) hn')
      (hsys.mono (fun _ h => (pow_two _).symm.trans h.1))
    have hh := (hx.euler.sub (hx.scale h₂)).same
      (((Jet.euler_deriv m hb n).scale (h₂.mul hδ)).mul hy hn') (hsys.mono fun _ h => h.2)
    simp only [hx0,hy0,zero_pow two_ne_zero,sub_zero,mul_zero] at hq
    simp only [mul_zero,zero_mul,zero_add,(disk_lead m hb).deriv,mul_one] at hh
    exact solve_linear hd hq hh

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.eichler_taylor
#print axioms DotsCurve.Center.Receiver.CM.QSeries.cusp_jets
end
