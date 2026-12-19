import ReciprocalSums.DescentConditions.CrossDMark

/-!  Invert on the true small disc and over each finite coefficient field.
The mark is 16 times an odd integer times the split polynomial 2−F. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open CM.Tate (add_norm_le sub_norm_le)
open WeierstrassCurve Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]

variable {m:ℚ} {j:ℕ}
section
variable {B:Points (m:C)→+C}
variable {F:Type*} [Field F] {κ:F→+*C}
variable {P Q:Points (m:C)}

theorem node_diff_small (s:Depth (m:C) j) (hp:ball (1/2) P) (hq:ball (1/2) Q) :
    ball (1/2) (P-Q) := by
  rw [sub_eq_add_neg]
  exact (Tube.sum (node_sample_bound s.mark) (by norm_num) hp (Tube.neg (by norm_num) hq)).1

theorem node_chart_lip (s:Depth (m:C) j) (hB:NormalLog (m:=m) B)
    (hp:ball (1/2) P) (hq:ball (1/2) Q) :
    ‖(B P-spot P)-(B Q-spot Q)‖ ≤ ‖spot P-spot Q‖/2 ∧
      ‖B P-B Q‖=‖spot P-spot Q‖ := by
  have hr:=node_diff_small s hp hq
  have hh:=spot_increment (node_sample_bound s.mark) ⟨hq.1,hq.2.trans (by norm_num)⟩
    ⟨hr.1,hr.2.trans (by norm_num)⟩
  rw [add_comm Q,sub_add_cancel,show ∀x y z:C,x-(y+z)=x-y-z by intros;ring] at hh
  have hv:‖spot P-spot Q‖=‖spot (P-Q)‖:=by
    by_cases h:spot (P-Q)=0
    · rw [h,sub_zero,norm_zero] at hh
      rw [h,norm_zero];linarith [norm_nonneg (spot P-spot Q)]
    have H := norm_dominates (a:=spot (P-Q)) (b:=spot P-spot Q-spot (P-Q))
      (hh.trans_lt (by linarith [norm_pos_iff.mpr h]))
    rwa [add_comm,sub_add_cancel] at H
  have hl:‖B (P-Q)-spot (P-Q)‖≤‖spot (P-Q)‖/2 :=
    (hB _ ⟨hr.1,hr.2.trans (by norm_num)⟩).2.trans
      (by nlinarith [norm_nonneg (spot (P-Q)),hr.2])
  rw [hv,←map_sub,(small_isometry hB hr).1]
  refine ⟨?_,rfl⟩
  have H:=sub_norm_le hl hh
  rw [map_sub] at H
  rw [show (B P-spot P)-(B Q-spot Q)=
      B P-B Q-spot (P-Q)-(spot P-spot Q-spot (P-Q)) by ring]
  exact H

theorem node_small_injective (s:Depth (m:C) j) (hB:NormalLog (m:=m) B)
    (hp:ball (1/2) P) (hq:ball (1/2) Q) (he:B P=B Q) : P=Q :=
  sub_eq_zero.mp ((small_isometry hB (node_diff_small s hp hq)).2.mp
    (by rw [map_sub,he,sub_self]))

theorem node_exp_full (s:Depth (m:C) j) (hB:NormalLog (m:=m) B)
    (hc:IsClosed (Set.range κ)) {d:F} (hκ:κ d=(m:C))
    {t:C} (ht:t∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2)) :
    ∃!P:Points d,ball (1/2) (pointHom κ hκ P) ∧ B (pointHom κ hκ P)=t := by
  let V:=pointHom κ hκ
  let R:C→C→Prop := fun x y=> ∃P:Points d,ball (1/2) (V P) ∧
      spot (V P)=x ∧ t-(B (V P)-x)=y

  have hm' : (m:C)≠0 := s.nonzero
  have hl' : (m:C)≠1 := s.not_one
  have make (x:C) (hx:x∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2)) :
      ∃y∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2),R x y := by
    obtain ⟨P,hp,he⟩:=parametric hc hm' hl' (node_sample_bound s.mark) hκ hx
    refine ⟨t-(B (V P)-x),⟨?_,?_⟩,⟨P,hp,he,rfl⟩⟩
    · obtain ⟨u,hu⟩:=log_mem hc hB hκ P ⟨hp.1,hp.2.trans (by norm_num)⟩
      obtain ⟨v,hv⟩:=ht.1
      obtain ⟨w,hw⟩:=hx.1
      exact ⟨v-(u-w),by rw [map_sub,map_sub,hu,hv,hw]⟩
    refine sub_norm_le ht.2 ?_
    rw [←he]
    exact (hB _ ⟨hp.1,hp.2.trans (by norm_num)⟩).2.trans
      (by nlinarith [hp.2,norm_nonneg (spot (V P))])
  have lip (x:C) (_:x∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2)) (u:C) (_:u∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2))
      (y v:C) (h:R x y) (h':R u v) : ‖y-v‖≤‖x-u‖/2 := by
    obtain ⟨P,hp,rfl,rfl⟩:=h
    obtain ⟨Q,hq,rfl,rfl⟩:=h'
    rw [show ∀x y:C,t-x-(t-y)= -(x-y) by intros;ring,norm_neg]
    exact (node_chart_lip s hB hp hq).1
  obtain ⟨x,_,P,hp,he,hf⟩:=contract hc (by norm_num) R make lip
  have hpt:B (V P)=t:=by
    calc
      B (V P)= (B (V P)-x)+x := (sub_add_cancel _ _).symm
      _=t := by linear_combination -hf
  refine ⟨P,⟨hp,hpt⟩,?_⟩
  intro Q hQ
  exact onPoints_injective κ hκ (node_small_injective s hB hQ.1 hp (hQ.2.trans hpt.symm))

theorem node_thin_unique (s:Depth (m:C) j) (hB:NormalLog (m:=m) B)
    {P Q:Geom (m:k)} (hp:thin m P) (hq:thin m Q)
    (he:B (local_view m P)=B (local_view m Q)) : P=Q :=
  (show Function.Injective (local_view m) from onPoints_injective evaluate2 (show evaluate2 (ι k (m:k))=(m:C) by simp [ReciprocalSums.Selmer.ι])) (node_small_injective s hB hp hq he)

theorem node_thin_mul (s:Depth (m:C) j) {P:Geom (m:k)} (hp:thin m P) (n:ℕ) :
    thin m ((2:ℕ)^n • P) := by
  unfold thin
  rw [map_nsmul]
  have H:=at_radius (node_sample_bound s.mark) (by norm_num) hp n
  exact ⟨H.1,H.2.trans (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num)))⟩

theorem node_thin_div (s:Depth (m:C) j) (hB:NormalLog (m:=m) B)
    {P:Geom (m:k)} (hp:thin m P) (n:ℕ) :
    (∃!Q:Geom (m:k),thin m Q ∧ (2:ℕ)^n • Q=P) ↔
      ‖B (local_view m P)‖≤(1/2:ℝ)^n*(1/2) := by
  have h₂:(2:C)^n≠0:=pow_ne_zero _ two_ne_zero
  constructor
  · rintro ⟨Q,⟨hQ,rfl⟩,_⟩
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,
      CM.Tate.two_norm,(small_isometry hB hQ).1]
    exact mul_le_mul_of_nonneg_left hQ.2 (by positivity)
  intro ht
  obtain ⟨S,hS,T,rfl⟩:=over_finite (m:=m) P
  let κ:=evaluate2.comp S.val.toRingHom
  have hκ:κ (m:S)=(m:C):=map_ratCast _ _
  have H:=hp
  unfold thin at H
  rw [hold_eq] at H
  rw [hold_eq] at ht
  let z:=B (pointHom κ hκ T)/(2:C)^n
  have hz:z∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inside κ (1/2) := by
    obtain ⟨x,hx⟩:=log_mem (field_closed S) hB hκ T ⟨H.1,H.2.trans (by norm_num)⟩
    refine ⟨⟨x/(2:S)^n,by rw [map_div₀,map_pow,map_ofNat,hx]; rfl⟩,?_⟩
    unfold z
    rw [norm_div,norm_pow,CM.Tate.two_norm,div_le_iff₀ (by positivity),mul_comm]
    exact ht
  obtain ⟨Q,⟨hq,he⟩,_⟩:=node_exp_full s hB (field_closed S) hκ hz
  have hq':thin m (hold S m Q):=by unfold thin;rw [hold_eq];exact hq
  have he':(2:ℕ)^n • hold S m Q=hold S m T := by
    apply node_thin_unique s hB (node_thin_mul s hq' n) hp
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hold_eq,hold_eq]
    change (2:C)^n*B (pointHom κ hκ Q)=B (pointHom κ hκ T)
    change B (pointHom κ hκ Q)=z at he
    rw [he]
    unfold z
    rw [←mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ h₂]
  refine ⟨_,⟨hq',he'⟩,?_⟩
  rintro Q' ⟨hq'',he''⟩
  apply node_thin_unique s hB hq'' hq'
  have hh:=congrArg (fun P=>B (local_view m P)) (he''.trans he'.symm)
  simp only [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact mul_left_cancel₀ h₂ hh


end
open ReciprocalSums.EllipticCurves.Center
variable {B:Type} [AddCommGroup B] {Z:Points (m:C)→+C}
variable {t:G→Multiplicative B} {V:B→Geom (m:k)} {n:ℕ}

theorem node_divided_of_small (s:Depth (m:C) j) (hZ:NormalLog (m:=m) Z) (h:Shift t V)
    (hv:∀i,thin m (V i)) (he:∀i,‖Z (local_view m (V i))‖≤(1/2:ℝ)^n*(1/2)) :
    Divided t V n := by
  have roots (i:B) := (node_thin_div s hZ (hv i) n).mpr (he i)
  choose d hd using fun i=>(roots i).exists
  refine ⟨d,fun i=>(hd i).2,?_⟩
  intro g i
  apply (roots i).unique _ (hd i)
  refine ⟨thin_move g (hd _).1,?_⟩
  change (2:ℕ)^n • actHom (m:k) g _=V i
  rw [←map_nsmul,(hd _).2]
  exact (h g _).trans (congrArg V (sub_add_cancel _ _))

theorem divided_strike (s:Depth (m:C) j) (hZ:NormalLog (m:=m) Z)
    {g:G} (hg:cyclo 2 g) (h:Shift t V) (ht:∀σ∈inertia,t σ=1) :
    (Divided t V n → ∀i,‖Z (local_view m (strike j g (V i)))‖≤(1/2:ℝ)^n*(1/2)) ∧
    ((∀i,‖Z (local_view m (strike j g (V i)))‖≤(1/2:ℝ)^n*(1/2)) →
      Divided t (strike j g ∘ V) n) := by
  constructor
  · rintro ⟨d,hd,he⟩ i
    have hi (σ:G) (hσ:σ∈inertia) : act (m:k) σ (d i)=d i := by
      simpa only [ht σ hσ,toAdd_one,sub_zero] using he σ i
    have hm:=s.small_strike hg hi
    rw [←hd i,strike_smul,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      norm_mul,norm_pow,CM.Tate.two_norm,(small_isometry hZ hm).1]
    exact mul_le_mul_of_nonneg_left hm.2 (by positivity)
  refine node_divided_of_small s hZ (shift_strike j g h) ?_
  intro i
  apply s.small_strike hg
  intro σ hσ
  simpa only [ht σ hσ,toAdd_one,add_zero] using h σ i


end ReciprocalSums.CrossDyad.Node
