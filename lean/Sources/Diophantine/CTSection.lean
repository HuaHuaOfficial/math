import DotsCTFrobLog
import DotsCTSpotLip
import DotsCTParam
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact small logarithm / exponential over every closed dyadic subfield

The contraction estimates use the genuine addition law at both P and
Q, not a first-order estimate at 0 alone.  By solving on the image of
each field, as opposed to just C₂, the inverse stays in the same field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open CM.Tate (add_norm_le sub_norm_le)
open Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
variable {F:Type*} [Field F] {κ:F→+*C}
variable {m ε:ℚ} {K:ℕ} {B:Points (m:C)→+C}
variable {P Q:Points (m:C)}

theorem diff_small (s:Sample K ε m) (hp:ball (1/2) P) (hq:ball (1/2) Q) :
    ball (1/2) (P-Q) := by
  rw [sub_eq_add_neg]
  exact (Tube.sum (Tube.sample_bound s) (by norm_num) hp (Tube.neg (by norm_num) hq)).1

theorem chart_lip (s:Sample K ε m) (hB:NormalLog (m:=m) B)
    (hp:ball (1/2) P) (hq:ball (1/2) Q) :
    ‖(B P-spot P)-(B Q-spot Q)‖ ≤ ‖spot P-spot Q‖/2 ∧
      ‖B P-B Q‖=‖spot P-spot Q‖ := by
  have hr:=diff_small s hp hq
  have hh:=spot_increment (Tube.sample_bound s) ⟨hq.1,hq.2.trans (by norm_num)⟩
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

theorem small_injective (s:Sample K ε m) (hB:NormalLog (m:=m) B)
    (hp:ball (1/2) P) (hq:ball (1/2) Q) (he:B P=B Q) : P=Q :=
  sub_eq_zero.mp ((small_isometry hB (diff_small s hp hq)).2.mp
    (by rw [map_sub,he,sub_self]))

theorem log_mem (hc:IsClosed (Set.range κ)) (hB:NormalLog (m:=m) B)
    {d:F} (hκ:κ d=(m:C)) (P:Points d)
    (hp:ball 1 (pointHom κ hκ P)) :
    B (pointHom κ hκ P)∈Set.range κ := by
  refine hc.mem_of_tendsto (hB _ hp).1 (Eventually.of_forall ?_)
  intro n
  rw [sectionAt,←map_nsmul]
  obtain ⟨t,ht⟩:=spot_mem hκ ((2^n:ℕ) • P)
  exact ⟨t/(2:F)^n,by rw [map_div₀,ht,map_pow,map_ofNat]⟩

theorem exp_full (s:Sample K ε m) (hB:NormalLog (m:=m) B)
    (hc:IsClosed (Set.range κ)) {d:F} (hκ:κ d=(m:C))
    {t:C} (ht:t∈inside κ (1/2)) :
    ∃!P:Points d,ball (1/2) (pointHom κ hκ P) ∧ B (pointHom κ hκ P)=t := by
  let V:=pointHom κ hκ
  let R:C→C→Prop := fun x y=> ∃P:Points d,ball (1/2) (V P) ∧
      spot (V P)=x ∧ t-(B (V P)-x)=y
  obtain ⟨hm,hl,_⟩:=data s
  have hm' : (m:C)≠0 := by exact_mod_cast hm
  have hl' : (m:C)≠1 := by exact_mod_cast hl
  have make (x:C) (hx:x∈inside κ (1/2)) :
      ∃y∈inside κ (1/2),R x y := by
    obtain ⟨P,hp,he⟩:=parametric hc hm' hl' (Tube.sample_bound s) hκ hx
    refine ⟨t-(B (V P)-x),⟨?_,?_⟩,⟨P,hp,he,rfl⟩⟩
    · obtain ⟨u,hu⟩:=log_mem hc hB hκ P ⟨hp.1,hp.2.trans (by norm_num)⟩
      obtain ⟨v,hv⟩:=ht.1
      obtain ⟨w,hw⟩:=hx.1
      exact ⟨v-(u-w),by rw [map_sub,map_sub,hu,hv,hw]⟩
    refine sub_norm_le ht.2 ?_
    rw [←he]
    exact (hB _ ⟨hp.1,hp.2.trans (by norm_num)⟩).2.trans
      (by nlinarith [hp.2,norm_nonneg (spot (V P))])
  have lip (x:C) (_:x∈inside κ (1/2)) (u:C) (_:u∈inside κ (1/2))
      (y v:C) (h:R x y) (h':R u v) : ‖y-v‖≤‖x-u‖/2 := by
    obtain ⟨P,hp,rfl,rfl⟩:=h
    obtain ⟨Q,hq,rfl,rfl⟩:=h'
    rw [show ∀x y:C,t-x-(t-y)= -(x-y) by intros;ring,norm_neg]
    exact (chart_lip s hB hp hq).1
  obtain ⟨x,_,P,hp,he,hf⟩:=contract hc (by norm_num) R make lip
  have hpt:B (V P)=t:=by
    calc
      B (V P)= (B (V P)-x)+x := (sub_add_cancel _ _).symm
      _=t := by linear_combination -hf
  refine ⟨P,⟨hp,hpt⟩,?_⟩
  intro Q hQ
  exact onPoints_injective κ hκ (small_injective s hB hQ.1 hp (hQ.2.trans hpt.symm))

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.chart_lip
#print axioms DotsCT.LocalTwo.Unram.small_injective
#print axioms DotsCT.LocalTwo.Unram.log_mem
#print axioms DotsCT.LocalTwo.Unram.exp_full
end

/-!
# True algebraic dyadic division, preserving every coefficient field

The logarithm/exponential comparison is solved over a closed finite
extension containing the two coordinates, and uniqueness is tested in
C₂ itself. A divisible row of logarithms therefore gives translated
local division points, not just independent geometric choices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open WeierstrassCurve Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m ε:ℚ} {K:ℕ} {B:Points (m:C)→+C}

def thin (m:ℚ) (P:Geom (m:k)) : Prop := ball (1/2) (local_view m P)

theorem field_closed (S:IntermediateField k A) [FiniteDimensional k S] :
    IsClosed (Set.range (evaluate2.comp S.val.toRingHom)) := by
  let e:S→ₐ[k]C:=(IsScalarTower.toAlgHom k A C).comp S.val
  have h:=Submodule.isClosed_of_finiteDimensional (LinearMap.range e.toLinearMap)
  exact h

def hold (S:IntermediateField k A) (m:ℚ) : Points (m:S)→+Geom (m:k) :=
  pointHom S.val.toRingHom (by simp [AstraSelmer.ι])

theorem over_finite (P:Geom (m:k)) :
    ∃S:IntermediateField k A,FiniteDimensional k S ∧
      ∃Q:Points (m:S),hold S m Q=P := by
  cases P with
  | zero => exact ⟨⊥,inferInstance,0,rfl⟩
  | some x y h =>
    let S:=IntermediateField.adjoin k ({x,y}:Set A)
    let u:S:=⟨x,IntermediateField.subset_adjoin k _ (by simp)⟩
    let v:S:=⟨y,IntermediateField.subset_adjoin k _ (by simp)⟩
    have he:= (nonsingular_map S.val.toRingHom
      (show S.val.toRingHom (m:S)=ι k (m:k) by simp [AstraSelmer.ι]) u v).mp h
    exact ⟨S,by unfold S;infer_instance,.some u v he,rfl⟩

theorem hold_eq (S:IntermediateField k A) (Q:Points (m:S)) :
    local_view m (hold S m Q)=
      pointHom (evaluate2.comp S.val.toRingHom) (map_ratCast _ m) Q := by
  cases Q <;> rfl

theorem thin_unique (s:Sample K ε m) (hB:NormalLog (m:=m) B)
    {P Q:Geom (m:k)} (hp:thin m P) (hq:thin m Q)
    (he:B (local_view m P)=B (local_view m Q)) : P=Q :=
  (show Function.Injective (local_view m) from onPoints_injective evaluate2 (show evaluate2 (ι k (m:k))=(m:C) by simp [AstraSelmer.ι])) (small_injective s hB hp hq he)

theorem thin_mul (s:Sample K ε m) {P:Geom (m:k)} (hp:thin m P) (n:ℕ) :
    thin m ((2:ℕ)^n • P) := by
  unfold thin
  rw [map_nsmul]
  have H:=at_radius (Tube.sample_bound s) (by norm_num) hp n
  exact ⟨H.1,H.2.trans (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num)))⟩

theorem thin_move (g:G) {P:Geom (m:k)} (hp:thin m P) :
    thin m (act (m:k) g P) := by
  cases P with
  | zero => exact hp
  | some x y h =>
    have H (t:A) : ‖evaluate2 (g t)‖=‖evaluate2 t‖ := gal_norm g t
    have h₁:=H (y-(x-1))
    have h₂:=H (x-1)
    simp only [map_sub,map_one] at h₁ h₂
    let x₁:=evaluate2 x
    let y₁:=evaluate2 y
    let x₂:=evaluate2 (g x)
    let y₂:=evaluate2 (g y)
    change (y₁-(x₁-1)≠0 ∧ ‖(-1:C)/(y₁-(x₁-1))‖≤1) ∧ ‖-(x₁-1)/(y₁-(x₁-1))‖≤1/2 at hp
    change (y₂-(x₂-1)≠0 ∧ ‖(-1:C)/(y₂-(x₂-1))‖≤1) ∧ ‖-(x₂-1)/(y₂-(x₂-1))‖≤1/2
    change ‖y₂-(x₂-1)‖=‖y₁-(x₁-1)‖ at h₁
    change ‖x₂-1‖=‖x₁-1‖ at h₂
    refine ⟨⟨norm_ne_zero_iff.mp (h₁.symm ▸ norm_ne_zero_iff.mpr hp.1.1),?_⟩,?_⟩
    · simpa only [norm_div,norm_neg,h₁] using hp.1.2
    · simpa only [norm_div,norm_neg,h₁,h₂] using hp.2

theorem thin_div (s:Sample K ε m) (hB:NormalLog (m:=m) B)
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
  have hz:z∈inside κ (1/2) := by
    obtain ⟨x,hx⟩:=log_mem (field_closed S) hB hκ T ⟨H.1,H.2.trans (by norm_num)⟩
    refine ⟨⟨x/(2:S)^n,by rw [map_div₀,map_pow,map_ofNat,hx]; rfl⟩,?_⟩
    unfold z
    rw [norm_div,norm_pow,CM.Tate.two_norm,div_le_iff₀ (by positivity),mul_comm]
    exact ht
  obtain ⟨Q,⟨hq,he⟩,_⟩:=exp_full s hB (field_closed S) hκ hz
  have hq':thin m (hold S m Q):=by unfold thin;rw [hold_eq];exact hq
  have he':(2:ℕ)^n • hold S m Q=hold S m T := by
    apply thin_unique s hB (thin_mul s hq' n) hp
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hold_eq,hold_eq]
    change (2:C)^n*B (pointHom κ hκ Q)=B (pointHom κ hκ T)
    change B (pointHom κ hκ Q)=z at he
    rw [he]
    unfold z
    rw [←mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ h₂]
  refine ⟨_,⟨hq',he'⟩,?_⟩
  rintro Q' ⟨hq'',he''⟩
  apply thin_unique s hB hq'' hq'
  have hh:=congrArg (fun P=>B (local_view m P)) (he''.trans he'.symm)
  simp only [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact mul_left_cancel₀ h₂ hh

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.field_closed
#print axioms DotsCT.LocalTwo.Unram.over_finite
#print axioms DotsCT.LocalTwo.Unram.thin_move
#print axioms DotsCT.LocalTwo.Unram.thin_div
end

/-!
# Translated local division on a genuine finite quotient

One common section over the entire translated row, not a choice of
unrelated geometric roots.  The sufficient and necessary tests differ
by the fixed four times Frobenius polynomial. No division by it.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer G5.AstraFrob CM.AxisPair.Ray
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {B:Type} [AddCommGroup B] {Z:Points (m:C)→+C}
variable {t:G→Multiplicative B} {V:B→Geom (m:k)} {n:ℕ}

def Shift (t:G→Multiplicative B) (V:B→Geom (m:k)) : Prop :=
  ∀ g i,act (m:k) g (V i)=V (i+(t g).toAdd)

def Divided (t:G→Multiplicative B) (V:B→Geom (m:k)) (n:ℕ) : Prop :=
  ∃ d:B→Geom (m:k), (∀i,(2:ℕ)^n • d i=V i) ∧
    ∀g i,act (m:k) g (d (i-(t g).toAdd))=d i

def mark (g:G) (P:Geom (m:k)) : Geom (m:k) :=
  (4:ℕ) • (P+P+act (m:k) g P+act (m:k) g (act (m:k) g P))

theorem shifted_mark (g:G) (h:Shift t V) : Shift t (mark g ∘ V) := by
  intro σ i
  change actHom (m:k) σ (mark g (V i))=mark g (V (i+(t σ).toAdd))
  unfold mark
  rw [map_nsmul]
  change (4:ℕ) • act (m:k) σ _=_
  simp only [act_add,h _ _,show i+(t g).toAdd+(t σ).toAdd=i+(t σ).toAdd+(t g).toAdd by abel,
    show i+(t g).toAdd+(t g).toAdd+(t σ).toAdd=i+(t σ).toAdd+(t g).toAdd+(t g).toAdd by abel]

theorem mark_smul (g:G) (P:Geom (m:k)) (n:ℕ) :
    mark g (n • P)=n • mark g P := by
  have hh (Q:Geom (m:k)) : act (m:k) g (n • Q)=n • act (m:k) g Q :=
    map_nsmul (actHom (m:k) g) _ _
  unfold mark
  rw [hh,hh,←smul_add,←smul_add,←smul_add,smul_comm]

theorem divided_of_small (s:Sample K ε m) (hZ:NormalLog (m:=m) Z) (h:Shift t V)
    (hv:∀i,thin m (V i)) (he:∀i,‖Z (local_view m (V i))‖≤(1/2:ℝ)^n*(1/2)) :
    Divided t V n := by
  have roots (i:B) := (thin_div s hZ (hv i) n).mpr (he i)
  choose d hd using fun i=>(roots i).exists
  refine ⟨d,fun i=>(hd i).2,?_⟩
  intro g i
  apply (roots i).unique _ (hd i)
  refine ⟨thin_move g (hd _).1,?_⟩
  change (2:ℕ)^n • actHom (m:k) g _=V i
  rw [←map_nsmul,(hd _).2]
  exact (h g _).trans (congrArg V (sub_add_cancel _ _))

theorem small_mark (s:Sample K ε m) {g:G} (hg:cyclo 2 g)
    {P:Geom (m:k)} (hp:∀σ∈inertia,act (m:k) σ P=P) : thin m (mark g P) := by
  obtain ⟨Q,rfl,_⟩:=lift_invariant hp
  unfold thin mark
  rw [lift_act,lift_act,←map_add,←map_add,←map_add,←map_nsmul,lift_view]
  exact uniform_dec s (real_lift hg) (map_ratCast toC m) (map_ratCast (run g) m) Q

theorem divided_mark (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    {g:G} (hg:cyclo 2 g) (h:Shift t V) (ht:∀σ∈inertia,t σ=1) :
    (Divided t V n → ∀i,‖Z (local_view m (mark g (V i)))‖≤(1/2:ℝ)^n*(1/2)) ∧
    ((∀i,‖Z (local_view m (mark g (V i)))‖≤(1/2:ℝ)^n*(1/2)) →
      Divided t (mark g ∘ V) n) := by
  constructor
  · rintro ⟨d,hd,he⟩ i
    have hi (σ:G) (hσ:σ∈inertia) : act (m:k) σ (d i)=d i := by
      simpa only [ht σ hσ,toAdd_one,sub_zero] using he σ i
    have hm:=small_mark s hg hi
    rw [←hd i,mark_smul,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      norm_mul,norm_pow,CM.Tate.two_norm,(small_isometry hZ hm).1]
    exact mul_le_mul_of_nonneg_left hm.2 (by positivity)
  refine divided_of_small s hZ (shifted_mark g h) ?_
  intro i
  apply small_mark s hg
  intro σ hσ
  simpa only [ht σ hσ,toAdd_one,add_zero] using h σ i

variable {u:cutGroup χ→*Multiplicative B} {Y:B→Geom m} {logG:Geom m→+C}

def localShift (h:Splits χ) (a:GI) (u:cutGroup χ→*Multiplicative B) (g:G) :=
  u ⟨send a g,cut_send h a g⟩

theorem branch_mark (a:GI) (g:G) (P:Geom m) :
    branchAt m a ((4:ℕ) • stencil (send a g) P)=mark g (branchAt m a P) := by
  unfold mark stencil
  rw [map_nsmul,map_add,map_add,map_add,branch_move,branch_move,branch_move]

theorem on_mark (s:Sample K ε m) (h:Splits χ) (a:GI) {g:G} (hg:cyclo 2 g)
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Calibrated (emb a) δ logG)
    {P:Geom m} (hp:Quiet χ P) :
    ‖Z (local_view m (mark g (branchAt m a P)))‖≤(1/2:ℝ)^n*(1/2) ↔
      ‖(δ:C)*logG (stencil (send a g) P)‖≤2*(1/2:ℝ)^n := by
  have hm:=measured s h a hg hp
  rw [←branch_mark,view_branch,←matches_ball s hd hG hZ (P:=(4:ℕ) • stencil (send a g) P) ⟨hm.1,hm.2.trans (by norm_num)⟩,
      map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,mul_left_comm,norm_mul,nfour]
  constructor <;> intro hh <;> linarith

theorem at_branch (s:Sample K ε m) (h:Splits χ) (a:GI) {g:G} (hg:cyclo 2 g)
    (hd:δ≠0) (hG:Calibrated (emb a) δ logG)
    (hY:∀ w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd))
    (hu:∀ w:cutGroup χ,AtInertia 2 w.val→u w=1) (n:ℕ) :
    let V:=branchAt m a ∘ Y
    let t:=localShift h a u
    let Bound:=∀i,‖(δ:C)*logG (stencil (send a g) (Y i))‖≤2*(1/2:ℝ)^n
    (Divided t V n → Bound) ∧ (Bound → Divided t (mark g ∘ V) n) := by
  intro V t Bound
  obtain ⟨Z,hZ⟩:=Tube.extend (Tube.sample_bound s)
  have hv:Shift t V:=by
    intro σ i
    exact (branch_move a σ (Y i)).symm.trans
      (congrArg (branchAt m a) (hY ⟨_,cut_send h a σ⟩ i))
  have ht (σ:G) (hσ:σ∈inertia) : t σ=1:=hu ⟨_,cut_send h a σ⟩ (local_inertia a hσ)
  have hp (i:B) : Quiet χ (Y i):=by
    intro w hw
    simpa only [hu w hw,toAdd_one,add_zero] using hY w i
  have hr:=divided_mark (n:=n) s hZ hg hv ht
  have hb (i:B) := on_mark (n:=n) s h a hg hZ hd hG (hp i)
  exact ⟨fun d i=>(hb i).mp (hr.1 d i),fun h' =>hr.2 fun i=>(hb i).mpr (h' i)⟩

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.shifted_mark
#print axioms DotsCT.LocalTwo.Unram.divided_of_small
#print axioms DotsCT.LocalTwo.Unram.small_mark
#print axioms DotsCT.LocalTwo.Unram.divided_mark
#print axioms DotsCT.LocalTwo.Unram.on_mark
#print axioms DotsCT.LocalTwo.Unram.at_branch
end