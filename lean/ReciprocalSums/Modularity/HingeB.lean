import ReciprocalSums.PrincipalSeries.Level
import ReciprocalSums.Descent.SplitPrimes.Cycle
import ReciprocalSums.Descent.Norms.Orbit
import ReciprocalSums.Descent.QuadraticPairs.Port

/-! Synchronized old and depleted charts on the same true coefficient table.
Both charts use the same comparison of coefficient tables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
open ReciprocalSums.ModularForms.Cusp AxisPair QSeries QSeries.Quay Hilbert Tate Velu UpperHalfPlane Filter Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders NumberField
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors TensorProduct MatrixGroups

variable {m ε δ:ℚ} {p N q K T d:ℕ} {b:ℕ→ℤ} {L:PeriodPair} {α β:ℂ} {M:Model}
    (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)
open Return PrincipalTest

def OpenAt (M:Model) (d p:ℕ) : Prop :=
  ∀ {N:ℕ} {A:Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {H:AddSubgroup A} {z:ℍ}, Wide H → Shape o H z → Landing.chart M d z 2≠0

theorem opens (M:Model) (hd:1<d)
    (he:∀ᶠ z:ℍ in atImInfty, Landing.chart M d z 2≠0) :
    ∃B:ℕ,∀p>B,p.Prime→OpenAt M d p:=by
  obtain ⟨Z,hZ⟩:=chart_finite M hd he
  have hfin:(⋃z∈(Z:Set ℍ),locus z).Finite:=
    Z.finite_toSet.biUnion (fun z _=>locus_small z)
  obtain ⟨B,hB⟩:=hfin.bddAbove
  refine ⟨B,?_⟩
  intro p hb hp N A _ f o H z hw hz h₀
  obtain ⟨γ,hγ⟩:=hZ z h₀
  apply (not_le_of_gt hb) (hB ?_)
  exact Set.mem_iUnion.mpr ⟨γ•z,Set.mem_iUnion.mpr ⟨hγ,in_locus hp hw (hz.translate γ)⟩⟩

theorem square_disk (m:ℚ) (d:ℕ) (b:ℕ→ℤ) :
    eichlerDisk m (d^2) b=eichlerDisk m d b:=by
  funext t
  refine tsum_congr (fun n => ?_)
  have ha : a m (d^2) b n=a m d b n := by
    by_cases hn : n=0
    · simp [hn,a_zero]
    simp only [a,ite_eq_right hn]
    apply Finset.prod_congr rfl
    intro p hp
    have he : p∣d^2 ↔ p∣d :=
      ⟨(Nat.mem_primeFactors.mp hp).1.dvd_of_dvd_pow,fun h => dvd_pow h (by decide)⟩
    simp only [QSeries.factor,he]
  simp only [coeff,ha]

def scaledOdd (d:ℕ) (c:ℂ) := 2*((tame d).toList.prod:ℂ)*c

theorem at_any (he:WP.lam L α β=(m:ℂ)) (hN:1<N) (hd:δ≠0)
    (hb:Allow N b) (hp:Modular (m:=m) E N b δ) :
    ∃ M:Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 2≠0 := by
  have h : Periods N L (fun z => arg m N b ((δ:ℂ)/E.r) ↑z) := hp
  have tx : finite_cusps (fun z => WP.x L α β (arg m N b ((δ:ℂ)/E.r) z)) := by
    refine finite_outer (U:=WP.x L α β) hN hb h ?_
    intro t
    exact ((L.meromorphic_weierstrassP t).sub (.const _ _)).div (.const _ _)
  have ty : finite_cusps (fun z => E.y (arg m N b ((δ:ℂ)/E.r) z)) := by
    refine finite_outer (U:=E.y) hN hb h ?_
    intro t
    exact ((L.meromorphic_derivWeierstrassP t).div (.const _ _)).div (.const _ _)
  obtain ⟨M₀,hM⟩ := model_germ hN _ _ (x_mero m hb ((δ:ℂ)/E.r) L α β)
    (fun γ hγ z => (period_coordinates E (hp γ hγ z)).1) tx (x_at_infty E he hb hd)
    (y_mero m hb ((δ:ℂ)/E.r) E)
    (fun γ hγ z => (period_coordinates E (hp γ hγ z)).2) ty (y_at_infty E he hb hd)
  exact ⟨M₀,(param_at_infty E he hN hb hd hM).1,hM.mono fun _ h=>h.1⟩

theorem normalize_any (hd:δ≠0) (hp:Modular (m:=m) E N b δ) :
    ∃ δ':ℚ, δ'≠0 ∧ ‖(δ':ℚ_[2])‖≤1 ∧ Modular (m:=m) E N b δ' := by
  refine ⟨(δ.num:ℚ),Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hd),?_,?_⟩
  · rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  intro γ hγ z
  have h₀ : (δ.num:ℚ)=δ.den*δ := by
    have he := (div_eq_iff (show (δ.den:ℚ)≠0 from Nat.cast_ne_zero.mpr δ.den_nz)).mp δ.num_div_den
    exact he.trans (mul_comm _ _)
  have h : ∀ w:ℍ, arg m N b (((δ.num:ℚ):ℂ)/E.r) ↑w =
      δ.den • arg m N b ((δ:ℂ)/E.r) ↑w := by
    intro w
    rw [h₀,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
    unfold arg
    ring
  rw [h (γ•z),h z,←smul_sub]
  exact L.lattice.toAddSubgroup.nsmul_mem (hp γ hγ z) δ.den

theorem inflate (hp:Modular (m:=m) E d b δ) :
    Modular (m:=m) E (d^2) b δ:=by
  intro γ hγ z
  have hl:(d:ℤ)∣γ 1 0:=
    (show (d:ℤ)∣((d^2:ℕ):ℤ) by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide : 2≠0)).trans hγ
  simpa only [arg,eichler,square_disk] using hp γ hl z

theorem chart_scale (d:ℕ) (δ:ℚ) :
    ((effective d δ:ℚ):ℂ)/E.r=scaledOdd d ((δ:ℂ)/E.r):=by
  simp only [scaledOdd,effective,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  ring

def Frames (he:WP.lam L α β=(m:ℂ)) (hd:1<d) (hN:1<d^2) (b:ℕ→ℤ)
    (M M' J:Model) (δ:ℚ) : Prop :=
  δ≠0 ∧ ‖((effective d δ:ℚ):ℚ_[2])‖≤1 ∧
  Match E J m (effective d δ) (d^2) ∧
  Param M m hd (trim b [2]) (periodMap E he) ((δ:ℂ)/E.r) ∧
  Param M' m hN (trim b [2]) (periodMap E he) ((δ:ℂ)/E.r) ∧
  Param J m hN 0 (periodMap E he) (scaledOdd d ((δ:ℂ)/E.r)) ∧
  ∃B:ℕ,∀p>B,p.Prime→OpenAt M d p ∧ ClearAt M' (d^2) p ∧ ClearAt J (d^2) p

theorem acquire (he:WP.lam L α β=(m:ℂ)) (hd:1<d) (h2:2∣d)
    (hb:Allow d b) (hc:δ≠0) (hp:Modular (m:=m) E d (trim b [2]) δ) :
    ∃(hN:1<d^2)(M M' J:Model)(δ':ℚ),Frames E he hd hN b M M' J δ':=by
  obtain ⟨c,hc',hsmall,hmain⟩:=normalize_any E hc hp
  have hN:1<d^2:=by nlinarith
  have ha:=allow_trim hb [2]
  have ha':Allow (d^2) (trim b [2]):=by
    intro q hq h
    exact ha q hq (hq.dvd_of_dvd_pow h)
  obtain ⟨M,hM,hi⟩:=at_any E he hd hc' ha hmain
  obtain ⟨M',hM',hi'⟩:=at_any E he hN hc' ha' (inflate E hmain)
  have hm:Modular (m:=m) E (d^2) 0 (effective d c):=by
    simpa only [Nat.cast_one,one_mul] using cleared_modular E he hd h2 ha hmain 1
  have hn:=effective_ne d hc'
  obtain ⟨J,hJ⟩:=match_period E he hN hn hm
  have hparam:Param J m hN 0 (periodMap E he) (scaledOdd d ((c:ℂ)/E.r)):=by
    rw [←chart_scale E]
    exact (param_at_infty E he hN (allow_zero _) hn hJ).1
  obtain ⟨x,hx⟩:=opens M hd hi
  obtain ⟨y,hy⟩:=clean_at_all M' hN hi'
  obtain ⟨z,hz⟩:=clean_at_all J hN (hJ.mono fun _ h=>h.1)
  refine ⟨hN,M,M',J,c,hc',effective_int d (hsmall.trans (by norm_num)),hJ,hM,hM',hparam,
    max x (max y z),?_⟩
  intro p hp' hp₀
  exact ⟨hx p (by omega) hp₀,hy p (by omega) hp₀,hz p (by omega) hp₀⟩

theorem raised (he:WP.lam L α β=(m:ℂ)) (h:Frey.Narrow E m) :
    ∃(d:ℕ)(b:ℕ→ℤ)(hd:1<d)(hN:1<d^2)(M M' J:Model)(δ':ℚ),
      2∣d ∧ supports m d ∧ Allow d b ∧
      (∀q∈tame d,∀[Fact q.Prime],q∣ReciprocalSums.DescentCohomology.Geometry.bad m ∧ b q=ReciprocalSums.WeilPairing.FixedOdd.badTrace m q) ∧
      Frames E he hd hN b M M' J δ' :=by
  obtain ⟨d,b,δ,hd,h2,hs,hb,hcost,hδ,hmod⟩ := h
  obtain ⟨hN,M,M',J,δ',hsync⟩ := acquire E he hd h2 hb hδ hmod
  exact ⟨d,b,hd,hN,M,M',J,δ',h2,hs,hb,hcost,hsync⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
end
