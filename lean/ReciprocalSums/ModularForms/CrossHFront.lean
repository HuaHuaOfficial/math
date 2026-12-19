import ReciprocalSums.LocalEstimates.Tables
import ReciprocalSums.ModularForms.CrossHClass
import ReciprocalSums.Cohomology.CrossMBranch
import ReciprocalSums.Cohomology.CrossMFeed

/-! Euler deletion equivariance on the selected three-root curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed height)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
open CM.AxisPair.Angle (both coord₂ deep)
open CM.AxisPair.Pulse (erase_map)
open Angle (raised entry high_entry)
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}
variable {J₀:Type} {sm:RadicalFrame α β} {c₀':Oˣ}
variable {B C C' : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup C']
theorem erase_shift (l:List J₀) (a:J₀→Numerator) (w:J₀→B)
    (u:cutGroup χ→*Multiplicative B) (Y:B→Geom α β)
    (hY:∀g:cutGroup χ,∀i,move α β g (Y i)=Y (i+(u g).toAdd)) :
    ∀g:cutGroup χ,∀i,move α β g (eraseAt l a w Y i)=
      eraseAt l a w Y (i+(u g).toAdd):=by
  induction l with
  | nil=>exact hY
  | cons j l ih=>
    intro g i
    change move α β g ((a j).remove (w j) (eraseAt l a w Y) i)=
      (a j).remove (w j) (eraseAt l a w Y) (i+(u g).toAdd)
    simp only [Numerator.remove,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.slide,map_add,map_sub,map_zsmul,ih,sub_add_eq_add_sub]

def turnAt (α β:ℚ) (a:Numerator) (g:cutGroup χ) : Geom α β→+Geom α β :=
  a.base • (AddMonoidHom.id (Geom α β)) - a.trace • (show Geom α β →+ Geom α β from move α β g) +
    a.high • (move α β g).comp (move α β g)

def front (α β:ℚ) (l:List J₀) (a:J₀→Numerator) (g:J₀→cutGroup χ) :
    Geom α β→+Geom α β :=
  l.foldr (fun j T=>(turnAt α β (a j) (g j)).comp T) (AddMonoidHom.id _)

theorem front_read (l:List J₀) (a:J₀→Numerator)
    (g:J₀→cutGroup χ) (u:cutGroup χ→*Multiplicative B)
    (Y:B→Geom α β) (hY:∀σ:cutGroup χ,∀i,move α β σ (Y i)=Y (i+(u σ).toAdd)) :
    front α β l a g ∘ Y=eraseAt l a (fun j=> -(u (g j)).toAdd) Y:=by
  let w:J₀→B:=fun j=> -(u (g j)).toAdd
  induction l with
  | nil=>rfl
  | cons j l ih=>
    change turnAt α β (a j) (g j) ∘ (front α β l a g ∘ Y)=
      (a j).remove (w j) (eraseAt l a w Y)
    rw [ih]
    funext i
    have hw:=erase_shift l a (fun j=> -(u (g j)).toAdd) u Y hY (g j)
    simp only [turnAt,Function.comp_apply,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      Numerator.remove,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.slide,hw]
    simp only [w,←neg_add,sub_neg_eq_add,add_assoc]
    let V := eraseAt l a (fun j=> -(u (g j)).toAdd) Y
    let r := (u (g j)).toAdd
    change (a j).base • V i - (a j).trace • (move α β (g j) (V i)) +
      (a j).high • move α β (g j) (move α β (g j) (V i)) =
      (a j).base • V i - (a j).trace • V (i+r) + (a j).high • V (i+(r+r))
    have hV : ∀ t,move α β (g j) (V t)=V (t+r) := hw
    rw [hV i,hV (i+r),add_assoc]

theorem pile_front {M:Type} [Fintype M] (v:M→B)
    (Y V:M→Geom α β) (A:ℤ) (T:Geom α β→+Geom α β) (h:∀i,A • V i=T (Y i)) :
    A • CM.AxisPair.Integral.pile v V=T ∘ CM.AxisPair.Integral.pile v Y:=by
  classical
  funext i
  simp only [Pi.smul_apply,CM.AxisPair.Integral.pile,Function.comp_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [h]

theorem lower_row (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
    (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ)
    (M:Model) (D:Fibre X.S.e X.o n) :
    ∀g:cutGroup χ,∀i,
      move α β g (Angle.groupRow X.o X.πN ιc M R' P L a z α β D i)=
      Angle.groupRow X.o X.πN ιc M R' P L a z α β D (i+(both n b ψ g).toAdd):=by
  refine CM.AxisPair.Integral.pile_equivariant (diagram α β) (both n b ψ) (coord₂ L a z)
    (raised ιc M α β 1 X.o X.πN R' P D) ?_
  intro g
  obtain ⟨τ,hτ⟩:=T.coord n D g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change move α β g ((1:ℤ) • Triad.read ιc M α β (point X.πN X.o (CM.AxisPair.Angle.deep D R' P i))) =
    (1:ℤ) • Triad.read ιc M α β (point X.πN X.o (CM.AxisPair.Angle.deep D R' P (τ i)))
  rw [map_zsmul]
  exact congrArg ((1:ℤ) • ·) (move_value M α β (g:=g.val)
    (P:=point X.πN X.o (CM.AxisPair.Angle.deep D R' P i))
    (Q:=point X.πN X.o (CM.AxisPair.Angle.deep D R' P (τ i))) (hτ i).2)

theorem local_erase (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
    (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ)
    (M:Model) (D:Fibre X.S.e X.o n) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (l:List J₀) (δ:J₀→Numerator) (g:J₀→cutGroup χ) (A C:ℤ)
    (hd:∀i,A • raised ιc J α β 1 X.o X.πN R' P D i=
       front α β l δ g (C • raised ιc M α β 1 X.o X.πN R' P D i)) :
    let V:=Angle.groupRow X.o X.πN ιc J R' P L a z α β D
    let Y:=C • Angle.groupRow X.o X.πN ιc M R' P L a z α β D
    A • (branchAt α β b₀ ∘ V)=
        eraseAt l δ (fun j=> -(both n b ψ (g j)).toAdd) (branchAt α β b₀ ∘ Y):=by
  intro V Y
  have hY:∀g:cutGroup χ,∀i,move α β g (Y i)=Y (i+(both n b ψ g).toAdd):=by
    intro g i
    simp only [Y,Pi.smul_apply,map_zsmul]
    exact congrArg (C • ·) (lower_row (sm:=sm) T M D g i)
  have hp:A • V=front α β l δ g ∘ Y:=by
    have hp':=pile_front (coord₂ L a z) (raised ιc M α β 1 X.o X.πN R' P D)
      (raised ιc J α β 1 X.o X.πN R' P D) A
      (C • front α β l δ g) (by intro i;rw [hd,map_zsmul];rfl)
    rw [show A • V = _ from hp']
    funext i
    exact (map_zsmul (front α β l δ g) C _).symm
  rw [←erase_map,←front_read l δ g (both n b ψ) Y hY,←hp]
  funext i
  exact (map_zsmul (branchAt α β b₀) A (V i)).symm

theorem same_label
    (ht:Continuous b)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
      (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ)
    (M:Model) :
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P
      (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' M 1 z b L a ψ :=
  ⟨T.localConst,T.ontoLog,T.based,T.exactMark,T.centerMark,T.coord,
    entry (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' T.localConst T.centerMark M 1,
    fun n D=>high_entry (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' ht T.localConst D (T.coord n D) M 1⟩
end Pulse
end ReciprocalSums.CrossPrime.Triad

end
