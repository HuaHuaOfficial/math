import DotsCTFrobField
import Mathlib.Tactic.Module
import DotsCTFrobReduce
import DotsCTSplitLocal
import DotsCTReadLog

/-!
# No root-of-unity exceptional orbit for the Frobenius polynomial

A degree-independent multiplier [4](F²+F+[2]) was proved on the
actual unramified field.  The positive definite norm a²−ab+2b² gives
the exact nonzero resultant at each finite period.  In particular
every point enters the chart after an integer multiple, and no global
extension of the local logarithm changes its value there.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver
open Function AstraSelmer Filter WeierstrassCurve
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]

section Recurrence
variable {M:Type*} [AddCommGroup M] {φ:M→+M} {S:AddSubgroup M}

theorem iterate_rel (h:∀P:M,(4:ℕ) • (P+P+φ P+φ (φ P))∈S) (n:ℕ) :
    ∃a b:ℤ,a^2-a*b+2*b^2=2^n ∧
      ∀P:M,(4:ℕ) • (φ^[n] P-a • P-b • φ P) ∈S := by
  induction n with
  | zero => exact ⟨1,0,by norm_num,fun P=>by simp⟩
  | succ n ih =>
    obtain ⟨a,b,e,he⟩:=ih
    refine ⟨-2*b,a-b,?_,?_⟩
    · rw [pow_succ (2:ℤ) n,←e];ring
    intro P
    rw [iterate_succ_apply]
    convert S.add_mem (he (φ P)) (S.zsmul_mem (h P) b) using 1
    module

theorem resultant {n:ℕ} (hn:0<n) {a b:ℤ} (he:a^2-a*b+2*b^2=2^n) :
    0<(1-a)^2+(1-a)*b+2*b^2 := by
  have h₂:(1:ℤ)<2^n := one_lt_pow₀ (by norm_num) hn.ne'
  by_contra! hh
  have h : b=0 := by
    by_contra e
    nlinarith only [sq_pos_of_ne_zero e,sq_nonneg (2*(1-a)+b),hh]
  rw [h] at hh he
  nlinarith only [hh,he,h₂,sq_nonneg (a-1)]

theorem killed (h:∀P:M,(4:ℕ) • (P+P+φ P+φ (φ P))∈S) {n:ℕ} (hn:0<n) :
    ∃k:ℤ,0<k ∧ ∀P:M,φ^[n] P=P → k • P∈S := by
  obtain ⟨a,b,e,he⟩:=iterate_rel h n
  have hd:=resultant hn e
  refine ⟨4*((1-a)^2+(1-a)*b+2*b^2),by positivity,?_⟩
  intro P hp
  have e₁:=he P
  have e₂:=he (φ P)
  rw [hp] at e₁
  rw [←iterate_succ_apply,iterate_succ_apply',hp] at e₂
  convert S.add_mem (S.zsmul_mem e₁ (1-a+b))
    (S.zsmul_mem (S.add_mem e₂ (S.zsmul_mem (h P) b)) b) using 1
  module

end Recurrence

theorem returns (g:G) (x:L) : x∈periodicPts (run g) := by
  obtain ⟨n,hn,ζ,hζ,h⟩:=stabilizes x.property
  obtain ⟨R⟩:=row hn hζ h
  let y:ℕ→R.s := fun j=>⟨(g^j) ζ,(R.mem _).mpr ⟨g^j,rfl⟩⟩
  have hy (j:ℕ) : (run g)^[j] x=⟨(g^j) x.val,stable (g^j) x.property⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',ih]
      apply Subtype.ext
      change g ((g^j) x.val)=(g^(j+1)) x.val
      rw [pow_succ',AlgEquiv.mul_apply]
  obtain ⟨j,k,he,hn'⟩:∃j k,y j=y k ∧ j≠k := by
    by_contra h
    apply not_injective_infinite_finite y
    intro i j e
    by_contra hn'
    exact h ⟨i,j,e,hn'⟩
  have hh:(run g)^[j] x=(run g)^[k] x:=by
    rw [hy,hy]
    exact Subtype.ext ((R.shift (g^j)).symm.trans
      ((congrArg R.b (congrArg Subtype.val he)).trans (R.shift (g^k))))
  rcases lt_or_gt_of_ne hn' with h'|h'
  · exact mk_mem_periodicPts (by omega) (iterate_cancel (run g).injective hh.symm)
  · exact mk_mem_periodicPts (by omega) (iterate_cancel (run g).injective hh)

variable {K:ℕ} {ε m:ℚ}

def frob (g:G) (m:ℚ) := pointHom (run g) (map_ratCast (run g) m)
def view (m:ℚ) := pointHom toC (map_ratCast toC m)

theorem period (g:G) (P:Points (m:L)) : P∈periodicPts (frob g m) := by
  cases P with
  | zero => exact mk_mem_periodicPts (show 0<1 by decide) (show frob g m 0=0 from map_zero _)
  | some x y h =>
    have it (n:ℕ) :
        ∃q,(frob g m)^[n] (.some x y h)=.some ((run g)^[n] x) ((run g)^[n] y) q := by
      induction n with
      | zero => exact ⟨h,rfl⟩
      | succ n ih =>
        obtain ⟨q,hq⟩:=ih
        simp only [iterate_succ_apply',hq]
        exact ⟨(nonsingular_map (run g) (map_ratCast (run g) m) _ _).mpr q,rfl⟩
    obtain ⟨d,hd,hx⟩:=returns g x
    obtain ⟨e,he,hy⟩:=returns g y
    obtain ⟨q,hq⟩:=it (d*e)
    apply mk_mem_periodicPts (Nat.mul_pos hd he)
    change (frob g m)^[d*e] (.some x y h)=_
    rw [hq,Affine.Point.some.injEq]
    exact ⟨hx.mul_const e,hy.const_mul d⟩

def near (s:Sample K ε m) : AddSubgroup (Points (m:L)) :=
  (Tube.bounded (Tube.sample_bound s)).comap (view m)

theorem into_chart (s:Sample K ε m) {g:G} (hg:cyclo 2 g) (P:Points (m:L)) :
    ∃k:ℤ,0<k ∧ Tube.ball 1 (view m (k • P)) := by
  have h (Q:Points (m:L)) : (4:ℕ) • (Q+Q+frob g m Q+frob g m (frob g m Q))∈near s := by
    have H := uniform_dec s (real_lift hg) (map_ratCast toC m) (map_ratCast (run g) m) Q
    exact ⟨H.1,H.2.trans (by norm_num)⟩
  obtain ⟨d,hd,he⟩:=period g P
  obtain ⟨k,hk,hk'⟩:=killed h hd
  exact ⟨k,hk,hk' P he⟩

theorem chart_unique (s:Sample K ε m)
    (A₀ A₁ : Points (m:C) →+ C)
    (h₀:∀P,Tube.ball 1 P→Tendsto (Tube.sectionAt P) atTop (𝓝 (A₀ P)))
    (h₁:∀P,Tube.ball 1 P→Tendsto (Tube.sectionAt P) atTop (𝓝 (A₁ P)))
    (P:Points (m:L)) : A₀ (view m P) = A₁ (view m P) := by
  obtain ⟨g,hg⟩:=arithmetic_frob
  obtain ⟨k,hk,ht⟩:=into_chart s hg P
  have he:=tendsto_nhds_unique (h₀ _ ht) (h₁ _ ht)
  rw [map_zsmul,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at he
  exact mul_left_cancel₀ (show (k:C)≠0 by exact_mod_cast hk.ne') he

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.iterate_rel
#print axioms DotsCT.LocalTwo.Unram.resultant
#print axioms DotsCT.LocalTwo.Unram.killed
#print axioms DotsCT.LocalTwo.Unram.returns
#print axioms DotsCT.LocalTwo.Unram.period
#print axioms DotsCT.LocalTwo.Unram.into_chart
#print axioms DotsCT.LocalTwo.Unram.chart_unique
end

/-!
# Unramified center comparison for an actual C₂ reading

One embedding a of the algebraic numbers is selected for the reader.
Its absolute inertia and Frobenius are the restrictions of the genuine
local automorphisms. The same a works for every point, index, and level.
No continuity of the off-disk logarithm is used in the comparison.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer G5.AstraFrob Filter WeierstrassCurve CM.AxisPair.Ray
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "K₂" => ℚ_[2]
local notation "v" => (Rat.castHom K₂)
variable {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}

def emb (a:GI) : AA →+* C := (evaluate2.comp (closureMap v)).comp a.toRingEquiv.toRingHom

theorem actual_place (ρ:AA→+*C) : ∃a:GI,emb a=ρ := by
  let e:=evaluate2.comp (closureMap v)
  let _ : Algebra AA C:=e.toAlgebra
  let _ : SMul ℚ AA := (inferInstance:Algebra ℚ AA).toSMul
  let _ : SMul ℚ C := (inferInstance:Algebra ℚ C).toSMul
  let _ : IsScalarTower ℚ AA C:=IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let a:=ρ.toRatAlgHom.restrictNormal' AA
  exact ⟨a,RingHom.ext fun x=>ρ.toRatAlgHom.restrictNormal_commutes AA x⟩

theorem cut_send (h:Splits χ) (a:GI) (g:G) : send a g∈cutGroup χ := by
  change χ (a⁻¹*resGal v g*a)=1
  rw [System.conj_sign]
  exact h g

theorem branch_move (a:GI) (g:G) (P:Geom m) :
    branchAt m a (act m (send a g) P)=act (m:K₂) g (branchAt m a P) := by
  change mapGeom v m (act m a (act m (a⁻¹*resGal v g*a) P))=
    act (v m) g (mapGeom v m (act m a P))
  rw [←act_mul,←mul_assoc,mul_inv_cancel_left,act_mul,mapGeom_act]

def lift_pt (m:ℚ) : Points (m:L) →+ Geom (m:K₂) :=
  pointHom L.val.toRingHom (by simp [AstraSelmer.ι])
def local_view (m:ℚ) : Geom (m:K₂) →+ Points (m:C) :=
  pointHom evaluate2 (by simp [AstraSelmer.ι])

theorem lift_act (g:G) (P:Points (m:L)) :
    act (m:K₂) g (lift_pt m P)=lift_pt m (frob g m P) := by
  cases P <;> rfl

theorem lift_view (P:Points (m:L)) : local_view m (lift_pt m P)=view m P := by
  cases P <;> rfl

theorem view_branch (a:GI) (P:Geom m) :
    local_view m (branchAt m a P)=Tube.placePoint (emb a) m P := by
  cases P <;> rfl

def Quiet (χ:Quad ℚ) (P:Geom m) : Prop :=
  ∀w:cutGroup χ,AtInertia 2 w.val→act m w.val P=P

theorem lift_invariant {P:Geom (m:K₂)} (hh:∀g∈inertia,act (m:K₂) g P=P) :
    ∃!Q:Points (m:L),lift_pt m Q=P := by
  suffices ∃Q:Points (m:L),lift_pt m Q=P by
    obtain ⟨Q,hQ⟩:=this
    have hi:Function.Injective (lift_pt m):=onPoints_injective L.val.toRingHom (show L.val.toRingHom (m:L)=ι K₂ (m:K₂) by simp [AstraSelmer.ι])
    exact ⟨Q,hQ,fun Q' hQ'=>hi (hQ'.trans hQ.symm)⟩
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hy =>
    have he (g:G) (hg:g∈inertia) : g x=x ∧ g y=y := by
      have ht:=hh g hg
      rw [act_some,Affine.Point.some.injEq] at ht
      exact ht
    let u:L:=⟨x,in_L.mpr (fun g hg=>(he g hg).1)⟩
    let w:L:=⟨y,in_L.mpr (fun g hg=>(he g hg).2)⟩
    have hq:= (nonsingular_map L.val.toRingHom
      (show L.val.toRingHom (m:L)=ι K₂ (m:K₂) by simp [AstraSelmer.ι]) u w).mp hy
    exact ⟨.some u w hq,rfl⟩

theorem lift_branch (h:Splits χ) (a:GI) {P:Geom m} (hp:Quiet χ P) :
    ∃!Q:Points (m:L),lift_pt m Q=branchAt m a P := by
  have hh (g:G) (hg:g∈inertia) : act (m:K₂) g (branchAt m a P)=branchAt m a P := by
    rw [←branch_move]
    exact congrArg (branchAt m a) (hp ⟨_,cut_send h a g⟩ (local_inertia a hg))
  exact lift_invariant hh

theorem transported (h:Splits χ) (a:GI) {P:Geom m} (hp:Quiet χ P) :
    ∃Q:Points (m:L),lift_pt m Q=branchAt m a P ∧
      Tube.placePoint (emb a) m P=view m Q ∧
      ∀g:G,Tube.placePoint (emb a) m (act m (send a g) P)=view m (frob g m Q) := by
  obtain ⟨Q,hQ,_⟩:=lift_branch h a hp
  refine ⟨Q,hQ,by rw [←view_branch,←hQ,lift_view],?_⟩
  intro g
  rw [←view_branch,branch_move,←hQ,lift_act,lift_view]

theorem measured (s:Sample K ε m) (h:Splits χ) (a:GI) {g:G} (hg:cyclo 2 g)
    {P:Geom m} (hp:Quiet χ P) :
    let f:=act m (send a g)
    Tube.ball (1/2) (Tube.placePoint (emb a) m ((4:ℕ) • (P+P+f P+f (f P)))) := by
  intro f
  obtain ⟨Q,hQ,hv,hf⟩:=transported h a hp
  have h₂:Tube.placePoint (emb a) m (f (f P))=view m (frob g m (frob g m Q)):=by
    unfold f
    rw [←view_branch,branch_move,branch_move,←hQ,lift_act,lift_act,lift_view]
  rw [map_nsmul,map_add,map_add,map_add,hv,h₂]
  unfold f
  rw [hf,←map_add,←map_add,←map_add,←map_nsmul]
  exact uniform_dec s (real_lift hg) (map_ratCast toC m) (map_ratCast (run g) m) Q

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.actual_place
#print axioms DotsCT.LocalTwo.Unram.branch_move
#print axioms DotsCT.LocalTwo.Unram.lift_branch
#print axioms DotsCT.LocalTwo.Unram.transported
#print axioms DotsCT.LocalTwo.Unram.measured
end

/-!
# Uniform bound on the genuine finite unramified center rows

The fixed integral polynomial acts on the *actual* labels (both signs);
no normalization by the size of the finite group. Its specialization at
the trivial character is 4. The same calibration is used on and off the
small chart. No assertion about an integral division by the polynomial
is made, and its value at the center is not called a 2-adic unit.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer G5.AstraFrob Filter WeierstrassCurve CM.AxisPair.Ray IsUltrametricDist
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
variable {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {ρ:AA→+*C} {logG:Geom m→+C}

def NormalLog (B₀:Points (m:C)→+C) : Prop :=
  ∀P, Tube.ball 1 P → Tendsto (Tube.sectionAt P) atTop (𝓝 (B₀ P)) ∧
    ‖B₀ P-Tube.spot P‖≤‖Tube.spot P‖^2

theorem zero_of_spot {P:Points (m:C)} (hp:Tube.active P) (he:Tube.spot P=0) : P=0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    change y-(x-1)≠0 ∧ _ at hp
    change -(x-1)/(y-(x-1))=0 at he
    have he':= (div_eq_zero_iff.mp he).resolve_right hp.1
    have hx:=sub_eq_zero.mp (neg_eq_zero.mp he')
    have hy:=equation.mp h.1
    rw [hx,sub_self,mul_zero,zero_mul] at hy
    rw [hx,sub_self,sub_zero] at hp
    exact False.elim (hp.1 (sq_eq_zero_iff.mp hy))

theorem small_isometry {B₀:Points (m:C)→+C} (hb:NormalLog (m:=m) B₀)
    {P:Points (m:C)} (hp:Tube.ball (1/2) P) :
    ‖B₀ P‖=‖Tube.spot P‖ ∧ (B₀ P=0 ↔ P=0) := by
  have h:‖B₀ P-Tube.spot P‖≤‖Tube.spot P‖^2 := (hb P ⟨hp.1,hp.2.trans (by norm_num)⟩).2
  by_cases h₀:Tube.spot P=0
  · have he:=zero_of_spot (m:=m) hp.1 h₀
    rw [h₀,he,map_zero]
    simp
  have hr : ‖B₀ P-Tube.spot P‖<‖Tube.spot P‖ := by
    nlinarith [hp.2,norm_pos_iff.mpr h₀]
  have he:=norm_dominates (a:=Tube.spot P) (b:=B₀ P-Tube.spot P) hr
  rw [add_comm,sub_add_cancel] at he
  exact ⟨he,fun h'=>False.elim (h₀ (norm_eq_zero.mp (he.symm.trans (by rw [h',norm_zero])))),
    fun h'=>by rw [h',map_zero]⟩

theorem matches_ball (s:Sample K ε m) (hd:δ≠0) (hG:Calibrated ρ δ logG)
    {B₀:Points (m:C)→+C} (hb:NormalLog (m:=m) B₀)
    {P:Geom m} (hp:Tube.ball 1 (Tube.placePoint ρ m P)) :
    (δ:C)*logG P=B₀ (Tube.placePoint ρ m P) := by
  have hδ:(δ:C)≠0:=Rat.cast_ne_zero.mpr hd
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)).eventually
      (gt_mem_nhds (norm_pos_iff.mpr hδ))).exists
  change (1/2:ℝ)^k<‖(δ:C)‖ at hk
  let Q:=(2:ℕ)^k • P
  let R:=Tube.placePoint ρ m Q
  have hQ:Tube.ball ((1/2:ℝ)^k) R:=by
    unfold R Q
    rw [map_nsmul]
    exact Tube.at_level (Tube.sample_bound s) hp k
  have hs : (1/2:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hadd:=Tube.shrink (Tube.sample_bound s) hs hQ
  have ht:‖Tube.tag ρ (δ:C) Q‖≤1:=by
    change ‖Tube.ratio R/(δ:C)‖≤1
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hδ),one_mul,
      ←(Tube.relative_step (Tube.sample_bound s) R ⟨hQ.1,hQ.2.trans hs⟩).1,norm_div,
      CM.Tate.two_norm,div_le_iff₀ (by norm_num)]
    exact hadd.2.trans (by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_right hk.le (by norm_num))
  have hq:=(hG _ ht).1
  simp only [rational_step] at hq
  have he:=tendsto_nhds_unique hq
    ((hb (R+R) ⟨hadd.1,hadd.2.trans (by linarith)⟩).1.div_const (2*(δ:C)))
  rw [map_add] at he
  have e:(δ:C)*logG Q=B₀ R:=by rw [he];field_simp;ring
  unfold R Q at e
  rw [map_nsmul,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm] at e
  exact mul_left_cancel₀ (by norm_cast;positivity) e

theorem matches_every (s:Sample K ε m) (h:Splits χ) (a:GI)
    (hd:δ≠0) (hG:Calibrated (emb a) δ logG)
    {B₀:Points (m:C)→+C} (hb:NormalLog (m:=m) B₀)
    {P:Geom m} (hp:Quiet χ P) :
    (δ:C)*logG P=B₀ (Tube.placePoint (emb a) m P) := by
  obtain ⟨Q,_,hQ,_⟩:=transported h a hp
  obtain ⟨g,hg⟩:=arithmetic_frob
  obtain ⟨k,hk,he⟩:=into_chart s hg Q
  rw [map_zsmul,←hQ,←map_zsmul] at he
  have e:=matches_ball s hd hG hb he
  rw [map_zsmul,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,mul_left_comm] at e
  exact mul_left_cancel₀ (show (k:C)≠0 by exact_mod_cast hk.ne') e

def stencil (w:GI) (P:Geom m) := P+P+act m w P+act m w (act m w P)

theorem row_bound (s:Sample K ε m) (h:Splits χ) (hd:δ≠0) (hG:Calibrated ρ δ logG) :
    ∃w:cutGroup χ,AbsoluteFrob 2 w.val ∧
      ∀P:Geom m,Quiet χ P→
        ‖(δ:C)*logG (stencil w.val P)‖≤2 ∧
        (logG (stencil w.val P)=0 ↔ (4:ℕ) • stencil w.val P=0) := by
  obtain ⟨a,rfl⟩:=actual_place ρ
  obtain ⟨g,hg⟩:=arithmetic_frob
  obtain ⟨B₀,hb⟩:=Tube.extend (Tube.sample_bound s)
  refine ⟨⟨_,cut_send h a g⟩,local_frob a hg,?_⟩
  intro P hp
  let Q:=stencil (send a g) P
  let T:=Tube.placePoint (emb a) m ((4:ℕ) • Q)
  have hT:Tube.ball (1/2) T:=measured s h a hg hp
  have e:(δ:C)*logG ((4:ℕ) • Q)=B₀ T :=
    matches_ball s hd hG hb ⟨hT.1,hT.2.trans (by norm_num)⟩
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,mul_left_comm] at e
  have h₄:=small_isometry (m:=m) hb hT
  change ‖(δ:C)*logG Q‖≤2 ∧ (logG Q=0 ↔ (4:ℕ) • Q=0)
  constructor
  · have H:‖4*((δ:C)*logG Q)‖≤1/2:=by rw [e,h₄.1];exact hT.2
    rw [norm_mul,nfour] at H
    linarith
  refine ⟨fun hz=>?_,fun hz=>?_⟩
  · have ht:T=0 := h₄.2.mp (by rw [←e,hz,mul_zero,mul_zero])
    have hi:Function.Injective (Tube.placePoint (emb a) m):=onPoints_injective (emb a) (show emb a (ι ℚ m)=(m:C) by simp [AstraSelmer.ι])
    exact hi (ht.trans (map_zero _).symm)
  have he:=congrArg logG hz
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.small_isometry
#print axioms DotsCT.LocalTwo.Unram.matches_ball
#print axioms DotsCT.LocalTwo.Unram.matches_every
#print axioms DotsCT.LocalTwo.Unram.row_bound
end