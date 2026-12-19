import ReciprocalSums.LocalEstimates.Plate
import ReciprocalSums.LocalEstimates.Shift
import ReciprocalSums.LocalEstimates.Parcel

/-! Derivatives on the actual split-dyadic row. All faces use the same
primitive line at each label and the same joint deck. The descent on the
address module has the single factor 4 of TwistedDescent, not a deck norm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.DescentCohomology.Braid
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] {r n N q:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {χ:Quad ℚ}
  {τ:Γ ℚ} {U:Axes (Geom m)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact q.Prime]
  {δ:DyadicAt r π} {D:Fibre δ.e o (n+1)} {R:Reps A N q} {P:Split A q}
  {K:Type} [CommGroup K] {Δ:Distribution χ K} {I:Type} {v:I→Derivative.Place χ}

local notation "Labels₀" => Disk A (n+1)×(ZMod q)ˣ

def facePoint (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (m:ℚ) (d:ℤ) {e:A→+*ℤ_[2]} (D:Fibre e o (n+1)) (R:Reps A N q)
    (y:Labels₀→A) (v:I→Derivative.Place χ) (i:Labels₀) :=
  splitSource q o π ιc M m d (D.orbit (R.rep i.1.1).val i.1.2) (y i) v

def faceRow (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (m:ℚ) (d:ℤ) {e:A→+*ℤ_[2]} (D:Fibre e o (n+1)) (R:Reps A N q)
    (y:Labels₀→A) (v:I→Derivative.Place χ) (s:Finset I) (i:Labels₀) :=
  derived v (facePoint o π ιc M m d D R y v i) s

def AdmissibleSet (m:ℚ) (U:Axes (Geom m)) (τ:Γ ℚ) (r N B q a:ℕ)
    (v:I→Derivative.Place χ) : Prop :=
  (∀j,Active m r N B (v j)) ∧ (∀j,Pool N (v j).q q) ∧
    Function.Injective (fun j=>(v j).q) ∧
    ∀j,∃b,Counted U χ τ r a b (v j).q (v j).frob

structure Panel (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (M:Model)
    (m:ℚ) (d:ℤ) (δ:DyadicAt r π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (U:Axes (Geom m)) (τ:Γ ℚ) (Δ:Distribution χ K) (B:ℕ)
    (y:Labels₀→A) : Prop where
  transit : ∀j:Disk A (n+1), Transit o π ιc χ (n+1) B (D.orbit (R.rep j.1).val j.2)
  prim : ∀i:Labels₀,∀k,Primitive (D.orbit (R.rep i.1.1).val i.1.2) (y i) k
  line : ∀i:Labels₀,ladder (D.orbit (R.rep i.1.1).val i.1.2) (y i) q=Angle.deep D R P i
  cubes : ∀{J:Type} {a:ℕ} {v:J→Derivative.Place χ},AdmissibleSet m U τ r N B q a v →
    ∀i:Labels₀,Cube U τ r a Δ v (facePoint o π ιc M m d D R y v i)

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}

theorem panel_exists (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hτ:χ τ= -1) (ht:τ^2=1) (U:Axes (Geom m))
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (hq:2<q) (hU:Uniform o ιc M m d (n+1) B₀) :
    ∃(K:Type) (_:CommGroup K) (_:Fintype K) (Δ:Distribution χ K)
      (B:ℕ) (y:Labels₀→A),B₀≤B ∧ Panel o π ιc M m d δ D R P U τ Δ B y := by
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
variable (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p

theorem base_row (v:I→Derivative.Place χ) (i:Labels₀) :
    faceRow o π ιc M m d D R y v ∅ i =
      d • AxisPair.read ιc M m (point π o (Angle.deep D R P i)) := by
  simp only [faceRow,derived,indices,Finset.toList_empty,List.map_nil,Derivative.product,
    facePoint,splitSource,code_empty,one_mul,readAt]
  rw [p.line i]

theorem row_abel (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I) (i:Labels₀) :
    AbelianAt χ (faceRow o π ιc M m d D R y v s i) :=
  ((p.cubes hv i).abel s).product (indices v s)

theorem row_carries (hv:AdmissibleSet m U τ r N B q a v)
    (hs:∀g:cutGroup χ,∃σ:Equiv.Perm Labels₀,∀i, c (σ i)=c i+b g.val ∧
      g.val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P i))=
        liftJ ιc (point π o (Angle.deep D R P (σ i)))) (s:Finset I) :
    TwistedDescent.Carries χ b a c (faceRow o π ιc M m d D R y v s) := by
  unfold TwistedDescent.Carries
  intro g
  obtain ⟨σ,hσ⟩:=hs g
  refine ⟨σ,?_⟩
  intro i
  refine ⟨(hσ i).1,?_⟩
  have hj := (hσ i).2
  rw [←p.line i,←p.line (σ i)] at hj
  exact (p.transit i.1).derive_cross (p.transit (σ i).1) (Fact.out:q.Prime).pos
    hv.2.1 le_rfl hv.1 hv.2.2.1 (p.prim i) (p.prim (σ i)) hj (p.cubes hv i) (p.cubes hv (σ i)) s

theorem row_descent (hv:AdmissibleSet m U τ r N B q a v)
    (hs:∀g:cutGroup χ,∃σ:Equiv.Perm Labels₀,∀i, c (σ i)=c i+b g.val ∧
      g.val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P i))=
        liftJ ιc (point π o (Angle.deep D R P (σ i)))) (s:Finset I)
    (he:χ b₀=χ a₀) (hd:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (Q:Z→Geom m)
    (hq:∀j,(2:ℕ)^a • Q j =
      orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s)) j) :
    ∃z:Γ ℚ→Z→Geom m,TwistedDescent χ b a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))) Q z :=
  (p.row_carries hv hs s).descend (p.row_abel hv s) he hd hb hq

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
