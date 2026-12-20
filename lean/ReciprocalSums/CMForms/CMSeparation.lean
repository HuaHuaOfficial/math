import ReciprocalSums.CMForms.CMRamPair

/-! The equal-x locus at the two true shapes z and pz is controlled
by one level-pN holomorphic function, finite modulo SL₂ when its germ is
not identically zero. The same result excludes both signs at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open UpperHalfPlane Velu ReciprocalSums.ModularForms CongruenceSubgroup Filter Return Return.Landing
open scoped MatrixGroups Manifold Topology Classical

variable {N p : ℕ}

def mask (M : Model) (N : ℕ) (ho : Odd p) (z : ℍ) : ℂ :=
  Landing.chart M N z 0 * Landing.chart M N (multiple z p ho) 2 -
  Landing.chart M N z 2 * Landing.chart M N (multiple z p ho) 0

theorem cross_value (M : Model) (hN : 1<N) (hp : 1<p)
    (ho : Odd p) (i:Fin 3) (z:ℍ) :
    Landing.chart M N (multiple z p ho) i =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        ![second hp z,second (one_lt_mul_of_le_of_lt hp.le hN) z] (M i) := by
  have he : otherZ hN (multiple z p ho)=mulN (one_lt_mul_of_le_of_lt hp.le hN) z := by
    apply UpperHalfPlane.ext
    change (N:ℂ)*((p:ℂ)*z)=(↑(p*N:ℕ):ℂ)*z
    push_cast;ring
  rw [chart_val M hN,bothJ,he]
  rfl

theorem cross_regular (M : Model) (hN : 1<N) (hp : 1<p)
    (ho : Odd p) (i:Fin 3) (γ:SL(2,ℤ)) :
    ReciprocalSums.ModularForms.Regular (fun z:ℍ => Landing.chart M N (multiple (γ•z) p ho) i) := by
  simp_rw [cross_value M hN hp]
  have hr (k:Fin 2) :
      ReciprocalSums.ModularForms.Regular (fun z : ℍ =>
        ![second hp (γ•z),second (one_lt_mul_of_le_of_lt hp.le hN) (γ•z)] k) := by
    fin_cases k
    · exact regular_second hp γ
    · exact regular_second (one_lt_mul_of_le_of_lt hp.le hN) γ
  induction M i using MvPolynomial.induction_on with
  | C k =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact ReciprocalSums.ModularForms.Regular.const _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact ha.mul (hr i)

theorem mask_finite {M:Model} (hN : 1<N) (hp : 1<p)
    (ho : Odd p) (hn : ∃z:ℍ,mask M N ho z≠0) :
    ∃ B:Finset ℍ,∀z:ℍ, mask M N ho z=0 → ∃γ:SL(2,ℤ), γ•z ∈ B := by
  have hn' : 1<p*N := one_lt_mul_of_le_of_lt hp.le hN
  have ev (z:ℍ) (i:Fin 3) : Landing.chart M N z i=iev (second hN) z (M i) := by
    rw [chart_val M hN];rfl
  refine ReciprocalSums.ModularForms.finitely_many (f:=mask M N ho) hn' ?_ ?_ ?_ hn
  · intro γ hg z
    have hg' := ReciprocalSums.ModularForms.mem_level.mp hg
    rw [Nat.cast_mul] at hg'
    have hγ : γ∈Gamma0 N :=
      ReciprocalSums.ModularForms.mem_level.mpr (dvd_trans (dvd_mul_left _ _) hg')
    have hγ' : γ∈Gamma0 p :=
      ReciprocalSums.ModularForms.mem_level.mpr (dvd_trans (dvd_mul_right _ _) hg')
    unfold mask
    rw [cross_value M hN hp ho 0 (γ•z),cross_value M hN hp ho 2 (γ•z),
      cross_value M hN hp ho 0 z,cross_value M hN hp ho 2 z,
      ev (γ•z) 0,ev (γ•z) 2,ev z 0,ev z 2]
    simp only [iev,fixed_second hN γ hγ,jv_fixed γ,fixed_second hp γ hγ',fixed_second hn' γ hg]
  · intro γ
    have hl (i:Fin 3) : ReciprocalSums.ModularForms.Regular (fun z : ℍ => Landing.chart M N ((γ•z:ℍ):ℂ) i) := by
      simp_rw [ev];exact iev_regular _ hN γ
    have ha := (hl 0).mul (cross_regular M hN hp ho 2 γ)
    have hb := (hl 2).mul (cross_regular M hN hp ho 0 γ)
    simp only [mask,sub_eq_add_neg]
    have ng := (ReciprocalSums.ModularForms.Regular.const (-1)).mul hb
    simp only [neg_one_mul] at ng
    exact ha.add ng
  · intro z
    have ha (i:Fin 3) : AnalyticAt ℂ (fun w:ℂ => Landing.chart M N w i) z :=
      chart_holo M hN i _ z.im_pos
    have hb (i:Fin 3) : AnalyticAt ℂ (fun w:ℂ => Landing.chart M N ((p:ℂ)*w) i) z :=
      AnalyticAt.comp (g:=fun w:ℂ => Landing.chart M N w i) (f:=fun w:ℂ => (p:ℂ)*w)
        (x:=(z:ℂ)) (chart_holo M hN i _ (multiple z p ho).im_pos)
        (analyticAt_const.mul analyticAt_id)
    have hh : ReciprocalSums.ModularForms.A (mask M N ho) z := by
      apply (((ha 0).mul (hb 2)).sub ((ha 2).mul (hb 0))).congr
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp only [mask,Function.comp_apply,multiple,ofComplex_apply_of_im_pos hw,Pi.sub_apply,Pi.mul_apply]
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt hh)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! The two x coordinates cannot agree as modular functions;
the orders at the infinite cusp are 2 and 2p, with a certified leading
coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open UpperHalfPlane Filter Return Return.Landing ReciprocalSums.EllipticCurves.Good
open WeierstrassCurve QSeries ReciprocalSums.Selmer
open scoped Topology Classical
variable {N p : ℕ} {M:Model} {m δ:ℚ} {b:ℕ→ℤ} {c:ℂ}
    {V : ℂ →+ Points (m:ℂ)} {z:ℍ} {L:PeriodPair} {α β:ℂ}

theorem chart_x {hN : 1<N} (hm : m≠0) (hl : m≠1) (h : Param M m hN b V c)
    (hs : Landing.chart M N z 2≠0) :
    (V (arg m N b c z)).xRep 0=Landing.chart M N z 0 / Landing.chart M N z 2 := by
  rw [chart_val M hN z] at hs ⊢
  have hr : (leg (m:ℂ)).Nonsingular (coords M (bothJ hN z)) :=
    smooth_proj (delta_ne (by exact_mod_cast hm) (by exact_mod_cast hl)) (h z).1 ⟨2,hs⟩
  rw [arg,←(h z).2 hr,toPoint,Projective.Point.toAffine_of_Z_ne_zero hr hs]
  rfl

theorem mask_iff {hN : 1<N} (hm : m≠0) (hl : m≠1) (h : Param M m hN b V c)
    (ho:Odd p) (hs : Landing.chart M N z 2≠0)
    (ht : Landing.chart M N (multiple z p ho) 2≠0) :
    mask M N ho z=0 ↔ (V (arg m N b c z)).xRep 0 =
      (V (arg m N b c (multiple z p ho))).xRep 0 := by
  rw [chart_x hm hl h hs,chart_x hm hl h ht,div_eq_div_iff hs ht,mask,sub_eq_zero,
    mul_comm (Landing.chart M N z 2)]

theorem cusp_x (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hb : Allow N b) (hd : δ≠0) :
    Tendsto (fun z:ℍ => (qt z)^2 *
      (periodMap E he (arg m N b ((δ:ℂ)/E.r) z)).xRep 0) atImInfty (𝓝 (1/(δ:ℂ)^2)) := by
  have h₀ := (X_analytic E m hb hd).continuousAt.tendsto.comp
    (qt_zero.mono_right nhdsWithin_le_nhds)
  rw [X_zero E m hb] at h₀
  apply h₀.congr'
  filter_upwards [qt_zero.eventually (punctured E m hb hd)] with z hz
  rw [Function.comp_apply,lens_x E hz]
  have hs : (ReciprocalSums.EllipticCurves.E (m:ℂ)).Nonsingular (WP.x L α β (variableAt E m N b δ (qt z)))
      (E.y (variableAt E m N b δ (qt z))) := by
    rw [←he] -- replace only the coefficient of the curve, not the Euler parameter
    exact E.regular hz
  have heq : periodMap E he (arg m N b ((δ:ℂ)/E.r) z)=.some _ _ hs := by
    exact congrArg (onPoints (RingHom.id ℂ) (m:=WP.lam L α β) (n:=(m:ℂ)) he) (E.off hz)
  rw [heq];rfl

theorem mask_nonzero (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    {hN:1<N} (hm : m≠0) (hl : m≠1) (hb : Allow N b) (hd : δ≠0)
    (h : Param M m hN b (periodMap E he) ((δ:ℂ)/E.r))
    (ht : ∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 2≠0)
    (hp:1<p) (ho:Odd p) : ∃ z:ℍ,mask M N ho z≠0 := by
  have hpt : Tendsto (fun z => multiple z p ho) atImInfty atImInfty := by
    have h0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    have ha : (fun z => multiple z p ho) = ReciprocalSums.ModularForms.move p 0 h0 := by
      funext z
      apply UpperHalfPlane.ext
      simp [multiple,ReciprocalSums.ModularForms.move]
    rw [ha];exact ReciprocalSums.ModularForms.move_top _
  have h₁ := cusp_x E he hb hd
  have h₂ := h₁.comp hpt
  have h₃ := ((qt_zero.mono_right nhdsWithin_le_nhds).pow (2*(p-1))).mul h₁
  rw [zero_pow (by omega : 2*(p-1)≠0),zero_mul] at h₃
  by_contra! h₀
  have hx : 1/(δ:ℂ)^2=0 := by
    refine tendsto_nhds_unique h₂ (h₃.congr' ?_)
    filter_upwards [ht,hpt.eventually ht] with z hz hz'
    have ha := (mask_iff hm hl h ho hz hz').mp (h₀ z)
    dsimp only [Function.comp_apply]
    rw [ha,qt_multiple,←pow_mul,←mul_assoc,←pow_add,show 2*(p-1)+2=p*2 by omega]
  exact div_ne_zero one_ne_zero (pow_ne_zero _ (by exact_mod_cast hd : (δ:ℂ)≠0)) hx

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end


/-! Independent of the class number, exclude cancelling
opposite dyadic orientations WITHIN each fixed ideal class. The
primitive specialization is not the sum over distinct classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.CM.RealSlope WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N q₀ : ℕ} {f : Form p N}
    {π : A →+* ZMod N} {m δ : ℚ} {b : ℕ → ℤ}
    {L : PeriodPair} {α β : ℂ}
    [NeZero N] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
    [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem pair_large (o : Oriented A f) (S : DyadicAt p π)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) :
    ∃ M : Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ k:ℕ, 0<k → ∃ b₀:ℕ, ∀ n:ℕ, b₀≤n →
      ∀ (D:Fibre S.e o (n+1)) {q:ℕ} (R:Reps A N q)
        (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)), Acts D π R τ →
      ∀ (ιc:AA →+* ℂ) (j:Disk A (n+1)),
      let Y := Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList
      k • (Y j - Y (mate j)) ≠ 0 ∧ k • (Y j + Y (mate j)) ≠ 0 := by
  obtain ⟨W,hW,ht⟩ := param_period E he hN hb hδ hp
  obtain ⟨b₁,h₁⟩ := chart_safe o W hN (ht.mono fun _ hi => hi.1)
  refine ⟨W,hW,fun k hk => ?_⟩
  have hn : 1<N^2 := one_lt_pow₀ hN (by decide)
  have hb' : Allow (N^2) 0 := by intro r _ _;simp
  have hc : (k:ℚ)*effective N δ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (effective_ne N hδ)
  obtain ⟨Z,hZ,ht'⟩ := param_period E he hn hb' hc (cleared_modular E he hN hd hb hp k)
  have hd' := ht'.mono (fun _ hi => hi.1)
  obtain ⟨B₂,hB₂⟩ := chart_finite Z hn hd'
  obtain ⟨b₂,h₂⟩ := avoids o B₂
  have h₂' : ∀ {l : ℕ}, b₂≤l → ∀ {e : A →+* ℤ_[2]} {D : Fibre e o l}
      {I : Ideal A} {u : U l} {z : ℍ}, Clean I 2 → Shape o (D.orbit I u) z →
        Landing.chart Z (N^2) z 2≠0 := by
    intro l hl e D I u z hi hz h₀
    obtain ⟨γ,hγ⟩ := hB₂ z h₀
    exact h₂ hl hi hz γ hγ
  have hp' : 1<p := (Fact.out:p.Prime).one_lt
  have hod : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨B,hB⟩ := mask_finite hn hp' hod (mask_nonzero E he hm hl hb' hc hZ hd' hp' hod)
  obtain ⟨b₃,h₃⟩ := avoids o B
  refine ⟨max (max b₁ b₂) b₃,?_⟩
  intro n hn' D q R τ hτ ιc j
  have hs : Safe D N W := fun hi hz => h₁ (by omega) hi hz
  obtain ⟨z,hz,hz',hy,hy'⟩ := changed_pair hd ho hfans hu hτ E he hm hl hW hb hs ιc j hod
  have hi := (R.hN j.1).smaller hd
  let Y := Tube.changePoints τ b (read ιc W m ∘ D.genuine π R) (tame N).toList
  have htest :
      (plain ιc m (k • Y j)).xRep 0 ≠ (plain ιc m (k • Y (mate j))).xRep 0 := by
    intro hx
    have hv : mask Z (N^2) hod z=0 := by
      apply (mask_iff hm hl hZ hod (h₂' (by omega) hi hz) (h₂' (by omega) hi hz')).mpr
      rw [scaled_identity E he N k δ z,scaled_identity E he N k δ (multiple z p hod),←hy,←hy']
      rw [map_nsmul,map_nsmul] at hx
      exact hx
    obtain ⟨γ,hγ⟩ := hB z hv
    exact h₃ (by omega) hi hz γ hγ
  constructor
  · intro hx
    change k • (Y j-Y (mate j))=0 at hx
    rw [smul_sub,sub_eq_zero] at hx
    exact htest (by rw [hx])
  · intro hx
    change k • (Y j+Y (mate j))=0 at hx
    rw [smul_add,←eq_neg_iff_add_eq_zero] at hx
    exact htest (by rw [hx,map_neg,Affine.Point.xRep_neg])

theorem pair_non_torsion (o : Oriented A f) (S : DyadicAt p π)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) :
    ∃ M : Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ {q₀:ℕ} (R:Reps A N q₀) (ιc:AA →+* ℂ), ∃ b₀:ℕ, ∀ n:ℕ, b₀≤n →
      ∀ (D:Fibre S.e o (n+1)) (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)), Acts D π R τ →
      ∀ j:Disk A (n+1),
      let Y := Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList
      ¬ IsOfFinAddOrder (Y j - Y (mate j)) ∧ ¬ IsOfFinAddOrder (Y j + Y (mate j)) := by
  obtain ⟨M,hM,hn⟩ := pair_large o S hN hd ho hfans hu E he hm hl hb hδ hp
  refine ⟨M,hM,?_⟩
  intro q₀ R ιc
  obtain ⟨B,_,_,H⟩ := whole_tower o S R hN hd ho hfans ιc hm hl
  obtain ⟨q,hq,hqB,h2q,hi⟩ := fresh_inert ho B
  obtain ⟨r,hr,hrq,h2r,hj⟩ := fresh_inert ho q
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨k,hk,ck,ak,ρ,g,hg⟩ := lift_auxiliary q
  obtain ⟨k',hk',ck',ak',ρ',g',hg'⟩ := lift_auxiliary r
  obtain ⟨hclean,hfix⟩ := H q hqB hi k ρ g hg
  obtain ⟨hclean',hfix'⟩ := H r (hqB.trans hrq) hj k' ρ' g' hg'
  obtain ⟨b₀,h₀⟩ := hn (cap q*cap r) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  refine ⟨b₀,?_⟩
  intro n hn D τ hτ j
  let Y := Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList
  have hboth (s:GI) (hs:∀d,act m (s^2) (Y d)=Y d) :
      act m (s^2) (Y j-Y (mate j))=Y j-Y (mate j) ∧
      act m (s^2) (Y j+Y (mate j))=Y j+Y (mate j) := by
    let F := pointHom (s^2).toRingHom ((s^2).commutes m)
    change ∀ d,F (Y d)=Y d at hs
    change F (Y j-Y (mate j))=Y j-Y (mate j) ∧ F (Y j+Y (mate j))=Y j+Y (mate j)
    simp only [map_sub,map_add,hs,and_self]
  obtain ⟨hx,hy⟩ := hboth g (hfix D τ M b _)
  obtain ⟨hx',hy'⟩ := hboth g' (hfix' D τ M b _)
  have h := h₀ n hn D R τ hτ ιc j
  exact ⟨fun ht => h.1 (two_caps h2q h2r hrq.ne hclean hclean' hg hg' hx hx' ht),
         fun ht => h.2 (two_caps h2q h2r hrq.ne hclean hclean' hg hg' hy hy' ht)⟩
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end
