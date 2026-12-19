import ReciprocalSums.LocalEstimates.Duet
import ReciprocalSums.CMForms.CMBranch
import ReciprocalSums.CMForms.CMOneAction
import ReciprocalSums.Descent.SplitPrimes.Joint

/-! # Ordered CM translates in an arbitrary conductor prime to the translating prime

Never intersect with the original level twice: the new source ideal is
the product of the level, the word of direction ideals and the chosen
class representative. Words here may repeat a prime. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open PrincipalTest
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N n k q d r:ℕ} [NeZero N] {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} {e:A→+*ℤ_[2]} {I:Ideal A} {H:AddSubgroup A}
    {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ} {m:ℚ}

theorem twig_ne (π:A→+*ZMod N) (q:ℕ) : twig π q≠0:=by
  have hn:(N:A)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne N)
  have ht:(N:A)∈twig π q:=by
    unfold twig
    split
    · rename_i h
      rw [RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff]
      exact h
    · exact Submodule.mem_top
  exact fun he=>hn (by rw [he] at ht;exact ht)

theorem branch_ne (π:A→+*ZMod N) (s:List ℕ) : branch π s≠0:=by
  induction s with
  | nil=>simp [branch]
  | cons q s ih=>rw [branch_cons];exact mul_ne_zero (twig_ne π q) ih

/-- The d-level pair after the ordered word s. -/
def pressed (o:Oriented A f) (π:A→+*ZMod N) (I:Ideal A)
    (H:AddSubgroup A) (d:ℕ) (s:List ℕ) : PairClass :=
  Quotient.mk orbit
    ((reduce (twig π d * branch π s) I H).map o.i.toAddMonoidHom,
     (reduce (branch π s) I H).map o.i.toAddMonoidHom)

theorem twig_full (π:A→+*ZMod N) : twig π N=RingHom.ker π:=by
  have he:Head.part π (dvd_refl N)=π:=by
    ext x
    change (ZMod.castHom (dvd_refl N) (ZMod N)) (π x)=π x
    obtain ⟨a,ha⟩:=ZMod.intCast_surjective (π x)
    rw [←ha,map_intCast]
  rw [twig,dite_eq_left (dvd_refl N),he]

theorem origin (hc:Clean I N) (hh:H≤I.toAddSubgroup) :
    pressed o π I H N []=point π o H:=by
  have hl:reduce (RingHom.ker π) I H=level π H:=by
    unfold reduce level
    rw [mul_comm,hc.ker_inf]
    ext x
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hh h.1,h.2⟩⟩
  have h1:reduce 1 I H=H:=by
    unfold reduce
    rw [one_mul,inf_eq_left.mpr hh]
  rw [pressed,twig_full,show branch π []=1 by simp [branch],mul_one,hl,h1]
  rfl

theorem vertex (hi:I≠0) (hh:Full k I H)
    (hg:Hits ιc o k g (twig π q)) (J:Ideal A) (hj:J≠0) :
    g.val (coordJ ιc o (reduce J I H))=coordJ ιc o (reduce (twig π q*J) I H):=by
  rw [hg (J*I) (mul_ne_zero hj hi) _ (reduce_full J hh),reduce_mul]

theorem both_ends (hi:I≠0) (hh:Full k I H)
    (hg:Hits ιc o k g (twig π q)) (d:ℕ) (s:List ℕ) :
    g.val.toRingHom ∘ liftJ ιc (pressed o π I H d s)=
      liftJ ιc (pressed o π I H d (q::s)):=by
  have h:=vertex hi hh hg (branch π s) (branch_ne π s)
  have h':=vertex hi hh hg (twig π d * branch π s) (mul_ne_zero (twig_ne π d) (branch_ne π s))
  rw [mul_left_comm (twig π q) (twig π d)] at h'
  unfold pressed
  rw [branch_cons]
  funext i
  fin_cases i
  · exact h
  · exact h'

theorem push (hi:I≠0) (hh:Full k I H)
    (hg:Hits ιc o k g (twig π q)) (M:Model) (d:ℕ) (s:List ℕ) :
    actHom m g.val (read ιc M m (pressed o π I H d s))=
      read ιc M m (pressed o π I H d (q::s)):=
  move_value M m (both_ends hi hh hg d s)

variable [Fact r.Prime]
theorem at_disk (D:Fibre e o n) (I:Ideal A) (P:Split A r) (u:U n) (t:(ZMod r)ˣ) :
    Full (2^(n+2)*r) I (Hilbert.slice P (D.orbit I u) (some t.val)):=by
  constructor
  · intro x hx
    exact ((D.mem_left _ _).mp hx.1).1
  intro x hx
  rw [Hilbert.slice_mem,Nat.cast_mul,mul_assoc]
  exact ⟨D.conductor_mem (I.mul_mem_left _ hx) u,
    by simp only [Hilbert.form_some,map_mul,map_natCast,ZMod.natCast_self,zero_mul,
      mul_zero,sub_zero]⟩

variable [Fintype (ClassGroup A)]
theorem same_children (D:Fibre e o n) (R:Reps A N r) (P:Split A r)
    (hg:Hits ιc o (2^(n+2)*r) g (twig π q)) (M:Model) (d:ℕ) (s:List ℕ)
    (j:Disk A n×(ZMod r)ˣ) :
    actHom m g.val (read ιc M m (pressed o π (R.rep j.1.1).val (Angle.deep D R P j) d s))=
      read ιc M m (pressed o π (R.rep j.1.1).val (Angle.deep D R P j) d (q::s)):=
  push (nonZeroDivisors.ne_zero (R.rep j.1.1).property)
    (at_disk D _ P j.1.2 j.2) hg M d s

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge

/-! Reconstruct the same pair of geometric tables with all labels
fixed before passing to the projected strip. An actual old-to-new
row relation is the input; no cancellation of an unpaid old factor.
Condensed from CT Peel and Orchard. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
open Solving
variable {J₀:Type} {sm:Sample K ε m} {c₀':Oˣ}


theorem trimAt_words (u:Oˣ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (n b:ℕ) (g:J₀→cutGroup χ) (l:List J₀) :
    ∀ᶠ i in U₀,∀j∈l,∀e:b≤H i,
       ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u (keep (n+1) e (trimAt u θ (η i) n (g j)))=
        ((oldTooth θ η U₀ n (g j)).1,red b (oldTooth θ η U₀ n (g j)).2):=by
  induction l with
  | nil=>simp
  | cons j l ih=>
    filter_upwards [ih,trimAt_limit u θ η U₀ n b (g j)] with i hr hj k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact hj
    · exact hr k h


variable {B C C' : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup C']

theorem erase_map (l:List J₀) (a:J₀→Numerator) (w:J₀→B)
    (φ:C→+C') (Y:B→C) :
    φ ∘ eraseAt l a w Y=eraseAt l a w (φ ∘ Y):=by
  induction l with
  | nil=>rfl
  | cons j l ih=>
    change φ ∘ (a j).remove (w j) (eraseAt l a w Y)=
      (a j).remove (w j) (eraseAt l a w (φ ∘ Y))
    rw [←ih]
    funext i
    simp only [Function.comp_apply,Numerator.remove,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.slide,map_add,map_sub,map_zsmul]

theorem erase_shift (l:List J₀) (a:J₀→Numerator) (w:J₀→B)
    (u:cutGroup χ→*Multiplicative B) (Y:B→Geom m)
    (hY:∀g:cutGroup χ,∀i,actHom m g.val (Y i)=Y (i+(u g).toAdd)) :
    ∀g:cutGroup χ,∀i,actHom m g.val (eraseAt l a w Y i)=
      eraseAt l a w Y (i+(u g).toAdd):=by
  induction l with
  | nil=>exact hY
  | cons j l ih=>
    intro g i
    change actHom m g.val ((a j).remove (w j) (eraseAt l a w Y) i)=
      (a j).remove (w j) (eraseAt l a w Y) (i+(u g).toAdd)
    simp only [Numerator.remove,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.slide,map_add,map_sub,map_zsmul,ih,sub_add_eq_add_sub]

def turnAt (m:ℚ) (a:Numerator) (g:cutGroup χ) : Geom m→+Geom m :=
  a.base • AddMonoidHom.id _ - a.trace • actHom m g.val +
    a.high • (actHom m g.val).comp (actHom m g.val)

def front (m:ℚ) (l:List J₀) (a:J₀→Numerator) (g:J₀→cutGroup χ) :
    Geom m→+Geom m :=
  l.foldr (fun j T=>(turnAt m (a j) (g j)).comp T) (AddMonoidHom.id _)

theorem front_read (l:List J₀) (a:J₀→Numerator)
    (g:J₀→cutGroup χ) (u:cutGroup χ→*Multiplicative B)
    (Y:B→Geom m) (hY:∀σ:cutGroup χ,∀i,actHom m σ.val (Y i)=Y (i+(u σ).toAdd)) :
    front m l a g ∘ Y=eraseAt l a (fun j=> -(u (g j)).toAdd) Y:=by
  let w:J₀→B:=fun j=> -(u (g j)).toAdd
  induction l with
  | nil=>rfl
  | cons j l ih=>
    change turnAt m (a j) (g j) ∘ (front m l a g ∘ Y)=
      (a j).remove (w j) (eraseAt l a w Y)
    rw [ih]
    funext i
    have hw:=erase_shift l a (fun j=> -(u (g j)).toAdd) u Y hY (g j)
    simp only [turnAt,Function.comp_apply,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      Numerator.remove,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.slide,hw]
    simp only [w,←neg_add,sub_neg_eq_add,add_assoc]

theorem pile_front {M:Type} [Fintype M] (v:M→B)
    (Y V:M→Geom m) (A:ℤ) (T:Geom m→+Geom m) (h:∀i,A • V i=T (Y i)) :
    A • Integral.pile v V=T ∘ Integral.pile v Y:=by
  classical
  funext i
  simp only [Pi.smul_apply,Integral.pile,Function.comp_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [h]


theorem lower_row (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
    sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ)
    (M:Model) (D:Fibre X.S.e X.o n) :
    ∀g:cutGroup χ,∀i,
      actHom m g.val (Angle.groupRow X.o X.πN ιc M R' P L a z m D i)=
      Angle.groupRow X.o X.πN ιc M R' P L a z m D (i+(both n b ψ g).toAdd):=by
  refine Integral.pile_equivariant (ordinary m) (both n b ψ) (coord₂ L a z)
    (raised ιc M m 1 X.o X.πN R' P D) ?_
  intro g
  obtain ⟨τ,hτ⟩:=T.coord n D g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val ((1:ℤ) • read ιc M m (point X.πN X.o (Angle.deep D R' P i))) =
    (1:ℤ) • read ιc M m (point X.πN X.o (Angle.deep D R' P (τ i)))
  rw [map_zsmul]
  exact congrArg ((1:ℤ) • ·) (move_value M m (g:=g.val)
    (P:=point X.πN X.o (Angle.deep D R' P i))
    (Q:=point X.πN X.o (Angle.deep D R' P (τ i))) (hτ i).2)

theorem local_erase (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
    sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ)
    (M:Model) (D:Fibre X.S.e X.o n) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (l:List J₀) (δ:J₀→Numerator) (g:J₀→cutGroup χ) (A C:ℤ)
    (hd:∀i,A • raised ιc J m 1 X.o X.πN R' P D i=
       front m l δ g (C • raised ιc M m 1 X.o X.πN R' P D i)) :
    let V:=Angle.groupRow X.o X.πN ιc J R' P L a z m D
    let Y:=C • Angle.groupRow X.o X.πN ιc M R' P L a z m D
    Shift (branchMap hs b₀ (both n b ψ)) (branchAt m b₀ ∘ Y) ∧
      A • (branchAt m b₀ ∘ V)=
        eraseAt l δ (fun j=> -(both n b ψ (g j)).toAdd) (branchAt m b₀ ∘ Y):=by
  intro V Y
  have hY:∀g:cutGroup χ,∀i,actHom m g.val (Y i)=Y (i+(both n b ψ g).toAdd):=by
    intro g i
    simp only [Y,Pi.smul_apply,map_zsmul]
    exact congrArg (C • ·) (lower_row (sm:=sm) T M D g i)
  constructor
  · intro σ i
    exact (ReciprocalSums.DescentCohomology.LocalTwo.Unram.branch_move b₀ σ (Y i)).symm.trans
      (congrArg (branchAt m b₀) (hY ⟨_,cut_send hs b₀ σ⟩ i))
  · have hp:A • V=front m l δ g ∘ Y:=by
      have hp':=pile_front (coord₂ L a z) (raised ιc M m 1 X.o X.πN R' P D)
        (raised ιc J m 1 X.o X.πN R' P D) A
        (C • front m l δ g) (by intro i;rw [hd,map_zsmul];rfl)
      rw [show A • V = _ from hp']
      funext i
      exact (map_zsmul (front m l δ g) C _).symm
    rw [←erase_map,←front_read l δ g (both n b ψ) Y hY,←hp]
    funext i
    exact (map_zsmul (branchAt m b₀) A (V i)).symm

variable {ζ:A₂} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}
    {f:G₂} {v':ℕ→Unram.L} {c' : Oˣ} {M:Model}

theorem same_label
    (ht:Continuous b)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
      sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ)
    (M:Model) :
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P
      sm.gates.1.ne' sm.gates.2.1.ne M 1 z b L a ψ :=
  ⟨T.localConst,T.ontoLog,T.based,T.exactMark,T.centerMark,T.coord,
    entry sm.gates.1.ne' sm.gates.2.1.ne T.localConst T.centerMark M 1,
    fun n D=>high_entry sm.gates.1.ne' sm.gates.2.1.ne ht T.localConst D (T.coord n D) M 1⟩

theorem row_recovered
    (sm:Sample K ε m)
    {r₁:ℕ} {ψ:cutGroup χ→*Digit r₁}
    (hd:Dialed χ b₀ θ u c')
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z) (hh:n+1≤r₁)
    (ht:∀σ∈inertia,branchMap hs b₀ ψ σ=1)
    {Y:I (n+1)×I r₁→Geom (m:k₂)}
    (hy:Shift (branchMap hs b₀
      (Angle.both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ) ψ)) Y) :
    ∃x:I (n+1)×I r₁→O,
      Recovered m n r₁ Z Y (combine (branchMap hs b₀
        ((shave (n+1)).comp ((ReciprocalSums.OnePlace.scale u.val).comp θ)))
        (branchMap hs b₀ ψ)) γ ζ c' f v' x := by
  obtain ⟨k,hk,hπ,ρ,he,hb⟩:=hd
  have hi:∀j,thin m (framed m Y j):=(marked_frame hs b₀ he hb hζ sm hy ht).1
  obtain ⟨x,hx⟩:=exact_measuring sm he hb hζ mu hf hfix hv hZ hh ht hy
  obtain ⟨h₁,h₂⟩:=thin_power sm (shifted_frame hy) hi (n+1)
  rw [branch_join] at h₁ hx
  exact ⟨x,h₁,h₂,hx⟩

theorem DeepReads.identify
    (sm:Sample K ε m)
    {B B':∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)}
    {P P':I (n+1)→Tape} {l:List J₀} {a:J₀→Numerator} {g:J₀→cutGroup χ}
    (hd:Dialed χ b₀ θ u c')
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z)
    (hL:∀ᶠ i in U₀,B i=eraseAt l a (trimAt u θ (η i) n ∘ g) ((2:ℤ) • B' i))
    (h₂:(2:O)∈maximalIdeal O) :
    let t:=branchMap hs b₀ ((shave (n+1)).comp ((ReciprocalSums.OnePlace.scale u.val).comp θ))
    let p:=fun i=>branchMap hs b₀ (η i)
    DeepReads m n f v' Z γ ζ c' (fun i=>height (r₀ i)) U₀ t p B P u →
    DeepReads m n f v' Z γ ζ c' (fun i=>height (r₀ i)) U₀ t p B' P' u →
    live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P)=
      live h₂ n (cascade l a (toothLimit ∘ oldTooth θ η U₀ n ∘ g))*2*
      live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P') := by
  intro t p' hR hR'
  obtain ⟨k,hk,hπ,ρ,he,hb⟩:=hd
  refine common_credit h₂ l a (oldTooth θ η U₀ n ∘ g) ?_
  intro b hu Φ E
  obtain ⟨p₁,x,Q,_,ht,hx,_,_,hq,hD⟩:=hR b hu
  obtain ⟨p₂,y,Q',_,ht',hy,_,_,hq',hD'⟩:=hR' b hu
  have hw:=trimAt_words u θ η U₀ n b g l
  obtain ⟨i,⟨⟨hi,hi'⟩,hwide⟩,hline⟩:=((((hD b).and (hD' b)).and hw).and hL).exists
  obtain ⟨e,hp₁,hh⟩:=hi
  obtain ⟨e',hp₂,hh'⟩:=hi'
  have hpp:p₁=p₂:=hp₁.symm.trans hp₂
  rw [←hpp] at hq' hh'
  have hu':=duet sm he hb hζ mu hf hfix hv hZ hu e hp₁ ht hq hh hq' hh' hline
  have hE:cascade l a (tooth ∘ ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u ∘ keep (n+1) e ∘ trimAt u θ (η i) n ∘ g) =
      cascade l a (fun j:J₀=>tooth ((oldTooth θ η U₀ n (g j)).1,red b (oldTooth θ η U₀ n (g j)).2)):=by
    unfold cascade
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    exact congrArg ((a j).eval ∘ tooth) (hwide j hj e)
  unfold Φ E
  have hfinal:=hu'.envelope h₂ hx hy
  dsimp only [Function.comp] at hfinal hE
  rw [hE] at hfinal
  exact hfinal


theorem Sail.fresh
    {P₀:I (n+1)→Tape} {l:List J₀} {δ:J₀→Numerator} {g v₀:J₀→cutGroup χ}
    (hP:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c' P₀)
    (hC:Continuous θ) (hd:Dialed χ b₀ θ u c') (hZ:NormalLog (m:=m) Z)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (M:Model)
    (hv₀:∀ᶠ i in U₀,∀j,trimAt u θ (η i) n (v₀ j)= -trimAt u θ (η i) n (g j))
    (hl:∀ᶠ i in U₀,∀(P:Split (𝓞 W) (r₀ i)) (R':Reps (𝓞 W) N (r₀ i)),
      R'.rep=X.R.rep→∀j,(1:ℤ) • raised ιc J m 1 X.o X.πN R' P (D (n+1)) j=
        front m l δ g ((2:ℤ) • raised ιc M m 1 X.o X.πN R' P (D (n+1)) j)) :
    ∃(Y':∀i,I (height (r₀ i))→Geom (m:k₂)) (P':I (n+1)→Tape),
      Sail sm hs b₀ X M ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n c' P' ∧
      ∀h₂:(2:O)∈maximalIdeal O,live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P₀)=
        live h₂ n (cascade l δ (toothLimit ∘ oldTooth θ η U₀ n ∘ v₀))*2*
        live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P') := by
  obtain ⟨B,ζ,α,γ,f,v',hζ,mu,hf,hfix,hv,hB,hR⟩:=hP
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p':=fun i=>branchMap hs b₀ (η i)
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp hC
  have hd₀:∀ᶠ i in U₀,IsLocallyConstant (p' i) ∧ (∀σ∈inertia,p' i σ=1):=by
    filter_upwards [hB,hr] with i hi hi'
    exact hi.clock hi'
  let H (i:ℕ) (Y':I (height (r₀ i))→Geom (m:k₂))
      (B':I (n+1)×I (height (r₀ i))→Geom (m:k₂))
      (x:I (n+1)×I (height (r₀ i))→O) : Prop :=
    Fed sm hs b₀ (r₀ i) n X M ιc π₀ z D b (E₀ i) (η i) Y' B' ∧
    Recovered m n (height (r₀ i)) Z B' (combine t (p' i)) γ ζ c' f v' x ∧
    B i=eraseAt l δ (trimAt u θ (η i) n ∘ v₀) ((2:ℤ) • B')
  have H₀:∀ᶠ i in U₀,∃Y' B' x,H i Y' B' x:=by
    filter_upwards [hB,hd₀,hh.eventually (eventually_ge_atTop (n+1)),hv₀,hl]
       with i hi hi' hhi hvi hli
    obtain ⟨a₀,φ,hx,hφ,ha,he,P,R,L,a,hrep,T,hj,_,hY⟩:=hi
    have T':=same_label (sm:=sm) hCb T M
    let Y':=branchAt m b₀ ∘ Integral.pile (Angle.address L a) (Angle.pay ιc M m 1 X.o π₀ R P)
    let B':=branchAt m b₀ ∘ Angle.groupRow X.o X.πN ιc M R P L a z m (D (n+1))
    obtain ⟨x,hx'⟩:=row_recovered sm hd hζ mu hf hfix hv hZ hhi hi'.2
      (T'.shifted (D (n+1)) hs b₀)
    refine ⟨Y',B',x,⟨a₀,φ,hx,hφ,ha,he,P,R,L,a,hrep,T',hj,rfl,rfl⟩,hx',?_⟩
    have hp:=(local_erase (sm:=sm) T M (D (n+1)) hs b₀ l δ g 1 2 (hli P R hrep)).2
    have hw:trimAt u θ (η i) n ∘ v₀=(fun j=> -trimAt u θ (η i) n (g j)):=funext hvi
    rw [hY,hw]
    have hmul:branchAt m b₀ ∘ ((2:ℤ) • Angle.groupRow X.o X.πN ιc M R P L a z m (D (n+1)))=
        (2:ℤ) • B':=by
      funext i
      simp only [Function.comp_apply,Pi.smul_apply,map_zsmul,B']
    rw [one_smul,hmul] at hp
    exact hp
  have ex (i:ℕ):∃Y' B' x,(∃Y' B' x,H i Y' B' x)→H i Y' B' x:=by
    by_cases ha:∃Y' B' x,H i Y' B' x
    · obtain ⟨Y',B',x,h⟩:=ha
      exact ⟨Y',B',x,fun _=>h⟩
    exact ⟨0,0,0,fun h=>False.elim (ha h)⟩
  choose Y' B' x hx using ex
  have HL:∀ᶠ i in U₀,H i (Y' i) (B' i) (x i):=H₀.mono fun i hi=>hx i hi
  obtain ⟨P',hP'⟩:=across (N:=n+1) (h:=fun i=>height (r₀ i)) (fun i=>beam u (x i)) U₀
  have ht (j:I (n+1)) : Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (fun k=>x i (j,k))) U₀
      (𝓝 (P' (unbeam u (n+1) j))) := by
    exact (tendsto_pi_nhds.mp hP' (unbeam u (n+1) j)).congr'
      (Eventually.of_forall fun i=>(tape_unbeam u (x i) j).symm)
  have hread:DeepReads m n f v' Z γ ζ c' (fun i=>height (r₀ i)) U₀ t p' B' P' u:=by
    intro k hk
    exact fixed_strait (γ:=γ) (ζ:=ζ) (c:=c') sm hf hv hZ hh t p'
      (fun i=>(2:ℕ)^(n+1) • framed m (B' i)) x (fun j=>P' (unbeam u (n+1) j)) ht hd₀
      (HL.mono fun _ hi=>hi.2.1) hk
  exact ⟨Y',P',⟨B',ζ,α,γ,f,v',hζ,mu,hf,hfix,hv,HL.mono (fun _ hi=>hi.1),hread⟩,
    fun h₂=>DeepReads.identify (hs:=hs) sm hd hζ mu hf hfix hv hZ
      (HL.mono fun _ hi=>hi.2.2) h₂ hR hread⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
