import DotsCTFrobLog
import ReceiverSplitCocycle
import DotsCTSection
import ReceiverSplitSigned
import ReceiverSplitInert
import ReceiverSplitConvolution

/-!
# An actual unramified center: character bounds at every finite quotient

For a geometric row indexed by J, u is the signed translation of the
ACTUAL labels c : J → B.  We permit arbitrary finite quotients B → D.
No denominator from the orbit size, quotient size, or inertia depth.
Both signs use the same absolute Frobenius.  The constant value 4
need not be a dyadic unit *before* passing to characteristic zero.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer G5.AstraFrob CM.AxisPair
open CM.Tate (add_norm_le)
open scoped Classical
local notation "C" => ℂ_[2]
variable {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {ρ:AA→+*C} {logG:Geom m→+C}
variable {B D J:Type} [AddCommGroup B] [Fintype B] [AddCommGroup D] [Fintype D] [Fintype J]

def euler (z:C) := 2+z+z^2

theorem euler_one : euler 1=4 := by norm_num [euler]

theorem euler_ne {z:C} {n:ℕ} (hn:0<n) (hz:z^n=1) : euler z≠0 := by
  intro he
  let φ:C→+C := AddMonoidHom.mulLeft z
  have h (P:C) : (4:ℕ) • (P+P+φ P+φ (φ P))∈(⊥:AddSubgroup C) := by
    change (4:ℕ) • (P+P+z*P+z*(z*P))=0
    rw [show P+P+z*P+z*(z*P)=euler z*P by unfold euler;ring,he,zero_mul,smul_zero]
  obtain ⟨k,hk,hk'⟩:=killed h hn
  have it (a:ℕ) : φ^[a] 1=z^a := by
    induction a with
    | zero => rw [pow_zero];rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      rfl
  have hh : k • (1:C)=0:=hk' 1 ((it n).trans hz)
  rw [zsmul_eq_mul,mul_one] at hh
  exact (show (k:C)≠0 by exact_mod_cast hk.ne') hh

theorem char_finite (η:AddChar D C) (t:D) :
    euler (η t)≠0 ∧ ‖η t‖=1 := by
  have hp:=Fintype.card_pos (α:=D)
  have h:(η t)^(Fintype.card D)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]
  refine ⟨euler_ne hp h,?_⟩
  have he:‖η t‖^(Fintype.card D)=1 := by rw [←norm_pow,h,norm_one]
  rcases lt_trichotomy ‖η t‖ 1 with hu|hu|hu
  · exact ((pow_lt_one₀ (norm_nonneg _) hu hp.ne').ne he).elim
  · exact hu
  exact ((one_lt_pow₀ hu hp.ne').ne' he).elim

def weighted (η:AddChar D C) (c:J→D) (Y:J→C) := ∑j,η (c j)*Y j

omit [Fintype D] in
theorem relabel (η:AddChar D C) (c:J→D) (Y:J→C) (P:Equiv.Perm J)
    (t:D) (ht:∀i,c (P i)=c i+t) :
    weighted η c (Y ∘ P) = η (-t)*weighted η c Y := by
  unfold weighted
  conv_rhs => rw [←Equiv.sum_comp P (fun i=>η (c i)*Y i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←mul_assoc,←AddChar.map_add_eq_mul,ht,show -t+(c i+t)=c i by abel]
  rfl

theorem through_pile (η:AddChar D C) (c:J→D) (Y:J→Geom m) (Z:Geom m→+C) :
    weighted η id (Z ∘ Integral.pile c Y)=weighted η c (Z ∘ Y) := by
  unfold weighted Integral.pile
  simp only [Function.comp_apply,id,map_sum,apply_ite Z,map_zero,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

def Evaluate (g:GI) (P:Geom m) (Z:Geom m→+C) (δ:ℚ) := (δ:C)*Z (stencil g P)

omit [Fintype B] [Fintype D] in
theorem polynomial_action (w:cutGroup χ) (Z:Geom m→+C) (d:ℚ)
    (u:cutGroup χ→*Multiplicative B) (c:J→B) (Y:J→Geom m)
    (h:∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧ act m g.val (Y i)=Y (τ i))
    (π:B→+D) (η:AddChar D C) :
    weighted η (π ∘ c) (fun i=>Evaluate w.val (Y i) Z d)=
      euler (η (-(π (u w).toAdd)))*(d:C)*weighted η (π ∘ c) (Z ∘ Y) := by
  obtain ⟨τ,hτ⟩:=h w
  let t:=π (u w).toAdd
  have hm (i:J) : (π ∘ c) (τ i)=(π ∘ c) i+t := by
    rw [Function.comp_apply,(hτ i).1,map_add];rfl
  have hr:=relabel η (π ∘ c) (Z ∘ Y) τ t hm
  have hr':=relabel η (π ∘ c) (Z ∘ Y ∘ τ) τ t hm
  let V:=Z ∘ Y
  have h₀ (i:J) : η ((π ∘ c) i)*Evaluate w.val (Y i) Z d=
      (d:C)*(η ((π ∘ c) i)*V i+η ((π ∘ c) i)*V i+
        η ((π ∘ c) i)*V (τ i)+η ((π ∘ c) i)*V (τ (τ i))) := by
    unfold Evaluate stencil
    rw [(hτ i).2,(hτ (τ i)).2,map_add,map_add,map_add]
    unfold V; simp only [Function.comp_apply]; ring
  change ∑i,η ((π ∘ c) i)*Evaluate w.val (Y i) Z d=_
  simp_rw [h₀]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  change (d:C)*(weighted η (π ∘ c) V+weighted η (π ∘ c) V+
    weighted η (π ∘ c) (V ∘ τ)+weighted η (π ∘ c) ((V ∘ τ) ∘ τ))=_
  change weighted η (π ∘ c) ((V ∘ τ) ∘ τ)=η (-t)*weighted η (π ∘ c) (V ∘ τ) at hr'
  change weighted η (π ∘ c) (V ∘ τ)=η (-t)*weighted η (π ∘ c) V at hr
  rw [hr',hr]
  unfold euler t V;ring

theorem weighted_bound (η:AddChar D C) (c:J→D) (Y:J→C) {r:ℝ} (hr:0≤r)
    (h:∀i,‖Y i‖≤r) : ‖weighted η c Y‖≤r := by
  suffices ∀s:Finset J,‖∑i∈s,η (c i)*Y i‖≤r from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,norm_zero];exact hr
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi]
    exact add_norm_le (by rw [norm_mul,(char_finite η (c i)).2,one_mul];exact h i) ih

theorem packet (s:Sample K ε m) (h:Splits χ) (hd:δ≠0) (hG:Ray.Calibrated ρ δ logG) :
    ∃w:cutGroup χ,AbsoluteFrob 2 w.val ∧
      ∀ {J B D:Type} [Fintype J] [AddCommGroup B] [AddCommGroup D] [Fintype D]
        (u:cutGroup χ→*Multiplicative B) (c:J→B) (Y:J→Geom m),
       (∀g:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u g).toAdd ∧ act m g.val (Y i)=Y (τ i)) →
       (∀i,Quiet χ (Y i)) → ∀ (π:B→+D) (η:AddChar D C),
        euler (η (-(π (u w).toAdd)))≠0 ∧
        ‖euler (η (-(π (u w).toAdd)))*(δ:C)*
          weighted η id (logG ∘ Integral.pile (π ∘ c) Y)‖≤2 := by
  obtain ⟨w,hw,hb⟩:=row_bound s h hd hG
  refine ⟨w,hw,?_⟩
  intro J B D _ _ _ _ u c Y hY hq π η
  refine ⟨(char_finite _ _).1,?_⟩
  rw [through_pile,←polynomial_action w logG δ u c Y hY π η]
  exact weighted_bound η (π ∘ c) _ (by norm_num) (fun i=>(hb _ (hq i)).1)

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.euler_one
#print axioms DotsCT.LocalTwo.Unram.euler_ne
#print axioms DotsCT.LocalTwo.Unram.char_finite
#print axioms DotsCT.LocalTwo.Unram.through_pile
#print axioms DotsCT.LocalTwo.Unram.polynomial_action
#print axioms DotsCT.LocalTwo.Unram.packet
end

/-!
# Integer translates before local Kummer division

The coefficient table is a sum of three point masses in B, with
coincidences counted. The forward shift in a point label is the
negative direction in the group ring. The same table acts before
or after the local branch. A successful test gives an honest local root
row and the required translated law at every local automorphism.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer G5.AstraFrob CM.AxisPair
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
variable {u:cutGroup χ→*Multiplicative B} {Y:B→Geom m} {logG:Geom m→+C}

def table (d i:B) : ℤ :=
  (if i=0 then 8 else 0)+(if i= -d then 4 else 0)+(if i= -(d+d) then 4 else 0)

theorem table_sum (d:B) : ∑i,table d i=16 := by
  simp [table,Finset.sum_add_distrib]

theorem table_apply {M:Type} [AddCommGroup M] (d:B) (T:B→M) (s:B) :
    ∑i,table d i • T (s-i) =
      (4:ℕ) • (T s+T s+T (s+d)+T (s+d+d)) := by
  simp only [table,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_zero,sub_neg_eq_add,←add_assoc]
  module

theorem table_branch (h:Splits χ) (a:GI) (g:G)
    (hY:∀ w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd)) :
    (fun s=>branchAt m a (∑i,table (localShift h a u g).toAdd i • Y (s-i))) =
      mark g ∘ (branchAt m a ∘ Y) := by
  let d:=(localShift h a u g).toAdd
  have he (i:B) : act m (send a g) (Y i)=Y (i+d):=hY ⟨_,cut_send h a g⟩ i
  funext s
  simp only [Function.comp_apply,←branch_mark,stencil,he,table_apply,d]

theorem from_table (s:Sample K ε m) (h:Splits χ) (a:GI) {g:G} (hg:cyclo 2 g)
    (hd:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hY:∀ w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd))
    (hu:∀ w:cutGroup χ,AtInertia 2 w.val→u w=1) (n:ℕ)
    (he:∀i,‖(δ:C)*logG (stencil (send a g) (Y i))‖≤2*(1/2:ℝ)^n) :
    Divided (localShift h a u) 
      (fun i=>branchAt m a (∑v,table (localShift h a u g).toAdd v • Y (i-v))) n := by
  rw [table_branch h a g hY]
  exact (at_branch s h a hg hd hG hY hu n).2 he

theorem paired_sides (s:Sample K ε m) (h:Splits χ) (ρ:AA→+*C)
    (hd:δ≠0) (hG:Ray.Calibrated ρ δ logG) :
    ∃ a:GI,emb a=ρ ∧ ∃g:G,cyclo 2 g ∧ AbsoluteFrob 2 (send a g) ∧
      ∀(u:cutGroup χ→*Multiplicative B) (c:J→B) (X:J→Geom m),
      (∀w:cutGroup χ,∃τ:Equiv.Perm J,∀i,c (τ i)=c i+(u w).toAdd ∧ act m w.val (X i)=X (τ i)) →
      (∀w:cutGroup χ,AtInertia 2 w.val→u w=1) → ∀n:ℕ,
      let t:=localShift h a u
      let V:=Integral.pile c X
      let bound:=∀i,‖(δ:C)*logG (stencil (send a g) (V i))‖≤2*(1/2:ℝ)^n
      (Divided t (branchAt m a ∘ V) n → bound) ∧
      (bound → Divided t (fun i=>branchAt m a (∑v,table (t g).toAdd v • V (i-v))) n) := by
  obtain ⟨a,rfl⟩:=actual_place ρ
  obtain ⟨g,hg⟩:=arithmetic_frob
  refine ⟨a,rfl,g,hg,local_frob a hg,?_⟩
  intro u c X hx hu n t V bound
  have hv:∀w:cutGroup χ,∀i,act m w.val (V i)=V (i+(u w).toAdd) :=
    Integral.pile_equivariant (ordinary m) u c X hx
  exact ⟨(at_branch s h a hg hd hG hv hu n).1,from_table s h a hg hd hG hv hu n⟩

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.table_sum
#print axioms DotsCT.LocalTwo.Unram.table_apply
#print axioms DotsCT.LocalTwo.Unram.table_branch
#print axioms DotsCT.LocalTwo.Unram.from_table
#print axioms DotsCT.LocalTwo.Unram.paired_sides
end

/-!
# Price one and the same signed center

All places use the geometrically reversed 2-mark P₀ of the fixed
center. No change in the level, auxiliary prime, logarithm calibration,
or signed tame character. The scalar test is not an assumption of
this theorem: each implication is stated separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Angle
open Velu Return Return.Landing QSeries G5.AstraOnePlace
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage AstraQuadraticOrder DotsCurve.Derivative
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram
open scoped Classical nonZeroDivisors DotsCurve.Center.System

local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {m:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {lg₀:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {hm:m≠0} {hl:m≠1} {e:A→+*ℤ_[2]}

omit [Fact r.Prime] in
theorem inertia_quiet (ho:Odd r) (hs:AstraRay.Signed r t ρ)
    (g:cutGroup χ) (hg:AtInertia 2 g.val) : ρ g=1 := by
  apply hs.2.2.1 g
  obtain ⟨Q,hQ,hc,hg⟩:=hg
  refine ⟨Q,hQ,?_,hg⟩
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ 2]
  obtain ⟨k,hk⟩:=ho
  omega

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
  [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.translated
    (T:Table o π π₀ ιc e R P hm hl M w z b lg₀ a ρ) :
    ∀g:cutGroup χ,∃τ:Equiv.Perm (Pair A r),∀i,
      address lg₀ a (τ i)=address lg₀ a i+(ρ g).toAdd ∧
      act m g.val (pay ιc M m w o π₀ R P i)=pay ιc M m w o π₀ R P (τ i) := by
  intro g
  obtain ⟨τ,hτ⟩:=T.centerMark g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val (w • read ιc M m (point π₀ o (layer R P i))) =
    w • read ιc M m (point π₀ o (layer R P (τ i)))
  rw [map_zsmul]
  exact congrArg (w • ·) (move_value M m (g:=g.val)
    (P:=point π₀ o (layer R P i)) (Q:=point π₀ o (layer R P (τ i))) (hτ i).2)

theorem Table.all_quiet (S:DyadicAt p π) (hπ:Facing.Reverse o π π₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hr:Odd r) (T:Table o π π₀ ιc S.e R P hm hl M w z b lg₀ a ρ)
    (i:Pair A r) : Unram.Quiet χ (pay ιc M m w o π₀ R P i) := by
  intro g hg
  exact new_pay o (hπ.marker S) ho hχ hd hu R.hq hr T.centerMark hg i M m w

variable {K:ℕ} {ε δ:ℚ} {logG:Geom m→+C}

/-- Literal signed input to the finite Artin payment. -/
theorem Table.cost (s:Sample K ε m)
    (T:Table o π π₀ ιc e R P hm hl M w z b lg₀ a ρ)
    (hr:Odd r) (hs:AstraRay.Signed r t ρ) (hχ:DotsCT.LocalTwo.Splits χ)
    (b₀:Γ ℚ) {g:G} (hg:cyclo 2 g)
    (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ logG) (n:ℕ) :
    let c:=address lg₀ a
    let X:=pay ιc M m w o π₀ R P
    let V:=Integral.pile c X
    let d:=fun σ=>(localShift hχ b₀ ρ σ).toAdd
    let κ:=table (d g)
    let hb:=∀i,‖(δ:C)*logG (stencil (send b₀ g) (V i))‖≤2*(1/2:ℝ)^n
    (Divided (localShift hχ b₀ ρ) (branchAt m b₀ ∘ V) n → hb) ∧
    (hb → Solving.LocalPrice n b₀ κ c X d) ∧ (∑v,κ v)=16 := by
  intro c X V d κ hb
  have hv:∀w:cutGroup χ,∀i,act m w.val (V i)=V (i+(ρ w).toAdd) :=
    Integral.pile_equivariant (ordinary m) ρ c X T.translated
  have hu:=inertia_quiet hr hs
  refine ⟨(at_branch s hχ b₀ hg hd hG hv hu n).1,?_,table_sum (d g)⟩
  intro h₀
  obtain ⟨W,hW,he⟩:=from_table s hχ b₀ hg hd hG hv hu n h₀
  refine ⟨W,fun i=>?_,he⟩
  exact (hW i).trans (Solving.charge_map κ (branchAt m b₀) V i)

end DotsCurve.Center.Receiver.CM.AxisPair.Angle
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Angle.inertia_quiet
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Angle.Table.translated
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Angle.Table.all_quiet
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Angle.Table.cost
end