import ReciprocalSums.LevelStructures.CrossKCorrect
import ReciprocalSums.LevelStructures.CrossKPlate
import ReciprocalSums.Descent.SplitPrimes.Cocycle

/-! Genuine finite labels and actual derived point rows for every admissible
set. Carry data are proved point by point before the common summation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
  {B B₀ a:ℕ} {γ τ:Γ ℚ} {U:Axes (Geom α β)}
  {d:ℤ}

open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Fibre Reps Split)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (Fans principal_frame subgroup_j)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray (square_pair)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (joint line_at transits deck inertia_residue disk_index)
open ReciprocalSums.EllipticCurves.TateImage (reflect square_ident)
open ReciprocalSums.EllipticCurves.Derivative (indices)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral (pile)
namespace TwistedDescent
variable {I:Type} [AddCommGroup I]   {e:ℕ} {b:Γ ℚ→I}
  {J:Type} [Fintype J] {c:J→I} {X:J→Geom α β} {a₀ b₀:Γ ℚ}

def Carries (χ:Quad ℚ) (b:Γ ℚ→I) (e:ℕ) (c:J→I) (X:J→Geom α β) :=
  ∀g:cutGroup χ,∃σ:Equiv.Perm J,∀i,c (σ i)=c i+b g.val ∧
    ∃A,AbelianAt χ A ∧ (2^e:ℕ) • A=move α β g (X i)-X (σ i)

theorem pile_abelian (c:J→I) (h:∀i,AbelianAt χ (X i)) (j:I) :
    AbelianAt χ (pile c X j) := by
  intro g hg
  unfold pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact h i g hg
  exact map_zero _

theorem Carries.total (hc:Carries χ b e c X) (g:cutGroup χ) (j:I) :
    ∃A,AbelianAt χ A ∧ (2^e:ℕ) • A =
      move α β g (pile c X j)-pile c X (j+b g.val) := by
  obtain ⟨σ,hs⟩:=hc g
  choose A hA using fun i=>(hs i).2
  refine ⟨pile c A j,pile_abelian c (fun i=>(hA i).1) _,?_⟩
  unfold pile
  rw [map_sum,Finset.smul_sum,
    ←Equiv.sum_comp σ (fun i=>if c i=j+b g.val then X i else 0),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [(hs i).1,add_left_inj]
  split_ifs
  · exact (hA i).2
  simp

end TwistedDescent

variable
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact q.Prime]
  {δ:DyadicAt r π} {D:Fibre δ.e o (n+1)} {R:Reps A N q} {P:Split A q}
  {K:Type} [CommGroup K] {Δ:Distribution χ K} {I:Type} {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ}

local notation "Labels₀" => ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1)×(ZMod q)ˣ

def facePoint (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (α β:ℚ) (d:ℤ) {e:A→+*ℤ_[2]} (D:Fibre e o (n+1)) (R:Reps A N q)
    (y:Labels₀→A) (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) (i:Labels₀) :=
  splitSource q o π ιc M α β d (D.orbit (R.rep i.1.1).val i.1.2) (y i) v

def faceRow (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (α β:ℚ) (d:ℤ) {e:A→+*ℤ_[2]} (D:Fibre e o (n+1)) (R:Reps A N q)
    (y:Labels₀→A) (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) (s:Finset I) (i:Labels₀) :=
  derived v (facePoint o π ιc M α β d D R y v i) s

def AdmissibleSet (α β:ℚ) (U:Axes (Geom α β)) (τ:Γ ℚ) (r N B q a:ℕ)
    (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) : Prop :=
  (∀j,Active α β r N B (v j)) ∧ (∀j,Pool N (v j).q q) ∧
    Function.Injective (fun j=>(v j).q) ∧
    ∀j,∃b,Counted U χ τ r a b (v j).q (v j).frob

structure Panel (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (α β:ℚ) (d:ℤ) (δ:DyadicAt r π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (U:Axes (Geom α β)) (τ:Γ ℚ) (Δ:Distribution χ K) (B:ℕ)
    (y:Labels₀→A) : Prop where
  transit : ∀j:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1), Transit o π ιc χ (n+1) B (D.orbit (R.rep j.1).val j.2)
  prim : ∀i:Labels₀,∀k,Primitive (D.orbit (R.rep i.1.1).val i.1.2) (y i) k
  line : ∀i:Labels₀,ladder (D.orbit (R.rep i.1.1).val i.1.2) (y i) q=deep D R P i
  cubes : ∀{J:Type} {a:ℕ} {v:J→ReciprocalSums.EllipticCurves.Derivative.Place χ},AdmissibleSet α β U τ r N B q a v →
    ∀i:Labels₀,Cube U τ r a Δ v (facePoint o π ιc M α β d D R y v i)

variable {y:(ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}

theorem panel_exists (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hτ:χ τ= -1) (ht:τ^2=1) (U:Axes (Geom α β))
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (hq:2<q) (hU:Uniform o ιc M α β d (n+1) B₀) :
    ∃(K:Type) (_:CommGroup K) (_:Fintype K) (Δ:Distribution χ K)
      (B:ℕ) (y:Labels₀→A),B₀≤B ∧ Panel o π ιc M α β d δ D R P U τ Δ B y := by
  obtain ⟨K,hK,hF,Δ,_,_,B,hT,hy⟩:=split_plate o δ ho hχ hτ ht U hd hf D R P hq hU
  choose y h using hy
  refine ⟨K,hK,hF,Δ,max B B₀,y,le_max_right _ _,?_,fun i=>(h i).1,
    fun i=>(h i).2.1,?_⟩
  · intro i
    refine ⟨fun l _ hl=> (hT i).base l ((le_max_left B B₀).trans_lt hl),?_⟩
    intro g w t ht hw
    obtain ⟨J,z,hJ,hz,htr⟩:=(hT i).all g ht hw
    exact ⟨J,z,fun l _ hl=>hJ l ((le_max_left B B₀).trans_lt hl),hz,htr⟩
  intro J e v hv i
  exact (h i).2.2 v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

namespace Panel
variable (p:Panel o π ιc M α β d δ D R P U τ Δ B y)
include p

theorem base_row (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) (i:Labels₀) :
    faceRow o π ιc M α β d D R y v ∅ i =
      d • read ιc M α β (point π o (deep D R P i)) := by
  simp only [faceRow,derived,indices,Finset.toList_empty,List.map_nil,Triad.product,
    facePoint,splitSource,code_empty,one_mul,readAt]
  rw [p.line i]

theorem row_abel (hv:AdmissibleSet α β U τ r N B q a v) (s:Finset I) (i:Labels₀) :
    AbelianAt χ (faceRow o π ιc M α β d D R y v s i) :=
  ((p.cubes hv i).abel s).product (indices v s)

theorem row_carries (hv:AdmissibleSet α β U τ r N B q a v)
    (hs:∀g:cutGroup χ,∃σ:Equiv.Perm Labels₀,∀i, c (σ i)=c i+b g.val ∧
      g.val.toRingHom ∘ liftJ ιc (point π o (deep D R P i))=
        liftJ ιc (point π o (deep D R P (σ i)))) (s:Finset I) :
    TwistedDescent.Carries χ b a c (faceRow o π ιc M α β d D R y v s) := by
  unfold TwistedDescent.Carries
  intro g
  obtain ⟨σ,hσ⟩:=hs g
  refine ⟨σ,?_⟩
  intro i
  refine ⟨(hσ i).1,?_⟩
  have hj := (hσ i).2
  rw [←p.line i,←p.line (σ i)] at hj
  exact derive_cross (p.transit i.1) (p.transit (σ i).1) (Fact.out:q.Prime).pos
    hv.2.1 le_rfl hv.1 hv.2.2.1 (p.prim i) (p.prim (σ i)) hj (p.cubes hv i) (p.cubes hv (σ i)) s

end Panel
end ReciprocalSums.CrossPrime.Triad
end
