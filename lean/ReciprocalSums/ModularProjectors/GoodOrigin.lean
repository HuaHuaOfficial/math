import ReciprocalSums.ModularProjectors.GoodJets
import ReciprocalSums.ModularProjectors.GoodLeading

/-! The uniformizing lift really comes from a rational chart
in the two j-invariants. The three properties used are a bounded
holomorphic lift on the half-plane, the period law, and its rationally
scaled primitive coefficients at infinity, with nonzero first term. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ReciprocalSums.ModularForms.Projector.Core
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing UpperHalfPlane Filter
open scoped Topology Classical MatrixGroups

variable {N : ℕ} {L : PeriodPair} {a d : ℂ} {m : ℚ}
  (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d) (he : WP.lam L a d=(m:ℂ))
  {F : ℍ → ℂ} {b : ℕ → ℚ}

theorem variable_real (hs : series (fun n => (b n:ℂ)/D.r) F) (ho : b 1≠0)
    (z : ℍ) : variableAt D (unitDisk b) (b 1) (QSeries.qt z) = F z := by
  have hr := D.rne
  have hn : (b 1:ℂ)≠0 := by exact_mod_cast ho
  rw [variableAt,unitDisk,disk_real D.rne hs]
  field_simp

theorem escape (hs : series (fun n => (b n:ℂ)/D.r) F) (hz : b 0=0) (ho : b 1≠0) :
    ∀ᶠ z : ℍ in atImInfty, F z ∉ L.lattice := by
  have hc := punctured D (normal_disk D.rne hs hz ho) ho
  filter_upwards [qt_zero.eventually hc] with z he'
  rwa [variable_real D hs ho] at he'

include he in
theorem marked_germ (hN : 1<N) (hf : F∈lifted N L)
    (hs : series (fun n => (b n:ℂ)/D.r) F) (hz : b 0=0) (ho : b 1≠0) :
    ∃ M : Model, ∀ᶠ z : ℍ in atImInfty, chart M N z 2 ≠ 0 ∧
      chart M N z 0 = chart M N z 2 * WP.x L a d (F z) ∧
      chart M N z 1 = chart M N z 2 * D.y (F z) := by
  have h₀ := normal_disk D.rne hs hz ho
  have ha {z : ℂ} (hp : 0<z.im) : AnalyticAt ℂ (F ∘ ofComplex) z :=
    a_of_diff hf.1.1 ⟨z,hp⟩
  have hx : Meromorphic (WP.x L a d) :=
    fun _ => ((L.meromorphic_weierstrassP _).sub (.const _ _)).div (.const _ _)
  have hy : Meromorphic D.y :=
    fun _ => ((L.meromorphic_derivWeierstrassP _).div (.const _ _)).div (.const _ _)
  have ixy := fun γ hg z => period_coordinates D (hf.2 γ hg z)
  obtain ⟨M,hM⟩ := model_germ hN
    (fun z => WP.x L a d (F (ofComplex z))) (fun z => D.y (F (ofComplex z)))
    (fun _ hp => (hx _).comp_analyticAt (ha hp))
    (fun γ hg z => by rw [ofComplex_apply,ofComplex_apply];exact (ixy γ hg z).1)
    (Cusp.finite_lift hN hf hx)
    ⟨Xreg D (unitDisk b) (b 1), X_analytic D h₀ ho, fun n => (cusp_jets D he h₀ ho n).1,by
      filter_upwards [qt_zero.eventually (punctured D h₀ ho)] with z hu
      rw [ofComplex_apply,lens_x D h₀ hu,variable_real D hs ho]⟩
    (fun _ hp => (hy _).comp_analyticAt (ha hp))
    (fun γ hg z => by rw [ofComplex_apply,ofComplex_apply];exact (ixy γ hg z).2)
    (Cusp.finite_lift hN hf hy)
    ⟨Yreg D (unitDisk b) (b 1), Y_analytic D h₀ ho, fun n => (cusp_jets D he h₀ ho n).2,by
      filter_upwards [qt_zero.eventually (punctured D h₀ ho)] with z hu
      rw [ofComplex_apply,lens_y D h₀ hu,variable_real D hs ho]⟩
  exact ⟨M,by simpa only [ofComplex_apply] using hM⟩

theorem ratio_bounds (hs : series (fun n => (b n:ℂ)/D.r) F)
    (hz : b 0=0) (ho : b 1≠0) :
    (∀ᶠ z : ℍ in atImInfty, D.y (F z) ≠0) ∧
    Tendsto (fun z : ℍ => WP.x L a d (F z)/D.y (F z)) atImInfty (𝓝 0) ∧
    Tendsto (fun z : ℍ => (D.y (F z))⁻¹) atImInfty (𝓝 0) := by
  have h₀ := normal_disk D.rne hs hz ho
  have ht := qt_zero.mono_right nhdsWithin_le_nhds
  have hu := qt_zero.eventually (punctured D h₀ ho)
  have hx := (X_analytic D h₀ ho).continuousAt.tendsto.comp ht
  have hy := (Y_analytic D h₀ ho).continuousAt.tendsto.comp ht
  rw [X_zero D h₀] at hx
  rw [Y_zero D h₀] at hy
  have hv : (-1:ℂ)/(b 1:ℂ)^3≠0 := by simp [ho]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hu,Tendsto.eventually_ne hy hv] with z hU hY
    rw [Function.comp_apply,lens_y D h₀ hU,variable_real D hs ho] at hY
    exact right_ne_zero_of_mul hY
  · have hw := (ht.mul hx).div hy hv
    rw [zero_mul,zero_div] at hw
    apply hw.congr'
    filter_upwards [hu] with z hU
    have hq : QSeries.qt z≠0 := Complex.exp_ne_zero _
    change QSeries.qt z * Xreg D (unitDisk b) (b 1) (QSeries.qt z) /
      Yreg D (unitDisk b) (b 1) (QSeries.qt z) = _
    rw [lens_x D h₀ hU,lens_y D h₀ hU,variable_real D hs ho,←mul_assoc,←pow_succ']
    exact mul_div_mul_left _ _ (pow_ne_zero 3 hq)
  have hw := (ht.pow 3).div hy hv
  rw [zero_pow (by decide : 3≠0),zero_div] at hw
  apply hw.congr'
  filter_upwards [hu] with z hU
  have hq : QSeries.qt z≠0 := Complex.exp_ne_zero _
  change QSeries.qt z ^ 3 / Yreg D (unitDisk b) (b 1) (QSeries.qt z) = _
  rw [lens_y D h₀ hU,variable_real D hs ho,←div_div,
    div_self (pow_ne_zero _ hq),one_div]

end ReciprocalSums.ModularForms.Projector.Core
end

/-! Simultaneous, globally convergent integral representatives
for every integer polynomial in j(z), j(Nz), obtained from E₄, Δ. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
open ReciprocalSums.ModularForms.Projector Center.Receiver.CM.QSeries Center.Receiver.CM.Return.Landing
open UpperHalfPlane ModularForm Filter analytic
open scoped MatrixGroups Classical

local notation "ιℤ" => Int.castRingHom ℂ
def val (x : IntCoord) (z : ℍ) := evalZ ιℤ z x

def e4 : IntCoord :=
  ⟨(four,fun z => E₄ z),by
    change Wheel.QAt E₄ (cx four)
    rw [four_q]
    exact Wheel.QAt.full E₄⟩

def disc : IntCoord :=
  ⟨(delta,fun z => ModularForm.discriminant z),by
    change Wheel.QAt ModularForm.discriminant (cx delta)
    rw [delta_q]
    exact Wheel.QAt.full (CuspForm.discriminant : ModularForm 𝒮ℒ 12)⟩

def Presented (f : ℍ → ℂ) : Prop :=
  ∃ A B : IntCoord, ∀ z : ℍ, val B z ≠ 0 ∧ val A z = val B z * f z

variable {N : ℕ} {f g : ℍ → ℂ}

lemma Presented.add (hf : Presented f) (hg : Presented g) : Presented (fun z => f z+g z) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,i⟩ := hg
  refine ⟨a*d+b*c,b*d,fun z => ?_⟩
  have ha := h z
  have hc := i z
  simp only [val,map_add,map_mul] at ha hc ⊢
  exact ⟨mul_ne_zero ha.1 hc.1,by rw [ha.2,hc.2];ring⟩

lemma Presented.mul (hf : Presented f) (hg : Presented g) : Presented (fun z => f z*g z) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,i⟩ := hg
  refine ⟨a*c,b*d,fun z => ?_⟩
  have ha := h z
  have hc := i z
  simp only [val,map_mul] at ha hc ⊢
  exact ⟨mul_ne_zero ha.1 hc.1,by rw [ha.2,hc.2];ring⟩

lemma both (hN : 1<N) (i : Fin 2) : Presented (fun z => bothJ hN z i) := by
  fin_cases i
  · refine ⟨e4^3,disc,fun z => ?_⟩
    unfold val
    rw [map_pow]
    change ModularForm.discriminant z ≠ 0 ∧ (E₄ z)^3 = ModularForm.discriminant z * ((E₄ z)^3/ModularForm.discriminant z)
    exact ⟨discriminant_ne_zero z,(mul_div_cancel₀ _ (discriminant_ne_zero z)).symm⟩
  · let t := dil_formula ιℤ (show N≠0 by omega)
    refine ⟨(t.pull e4)^3,t.pull disc,fun z => ?_⟩
    unfold val
    rw [map_pow]
    let y := otherZ hN z
    change ModularForm.discriminant y ≠ 0 ∧ (E₄ y)^3 = ModularForm.discriminant y * ((E₄ y)^3/ModularForm.discriminant y)
    exact ⟨discriminant_ne_zero y,(mul_div_cancel₀ _ (discriminant_ne_zero y)).symm⟩

lemma quotient (hN : 1<N) (P : MvPolynomial (Fin 2) ℤ) :
    Presented (fun z => MvPolynomial.eval₂Hom ιℤ (bothJ hN z) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(r:IntCoord),1,fun z => ?_⟩
    simp [val]
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,MvPolynomial.eval₂Hom_X'] using hp.mul (both hN i)

theorem homogeneous (hN : 1<N) (M : Model) :
    ∃ B : Coord IntCoord, ∃ V : IntCoord, ∀ z : ℍ, val V z ≠ 0 ∧
      ∀ i : Fin 3, val (B i) z = val V z * chart M N z i := by
  choose A T h using fun i => quotient hN (M i)
  refine ⟨![A 0*T 1*T 2,T 0*A 1*T 2,T 0*T 1*A 2],T 0*T 1*T 2,fun z => ?_⟩
  have ha (i : Fin 3) : val (T i) z ≠0 ∧ val (A i) z = val (T i) z * chart M N z i := by
    rw [chart_val M hN]
    exact h i z
  constructor
  · simp only [val,map_mul]
    exact mul_ne_zero (mul_ne_zero (ha 0).1 (ha 1).1) (ha 2).1
  intro i
  fin_cases i
  · change val (A 0*T 1*T 2) z = val (T 0*T 1*T 2) z * chart M N z 0
    have e := (ha 0).2
    simp only [val,map_mul] at e ⊢
    rw [e];ring
  · change val (T 0*A 1*T 2) z = val (T 0*T 1*T 2) z * chart M N z 1
    have e := (ha 1).2
    simp only [val,map_mul] at e ⊢
    rw [e];ring
  · change val (T 0*T 1*A 2) z = val (T 0*T 1*T 2) z * chart M N z 2
    have e := (ha 2).2
    simp only [val,map_mul] at e ⊢
    rw [e];ring

end ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
end
