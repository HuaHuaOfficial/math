import ReciprocalSums.LocalEstimates.Disk
import ReciprocalSums.LocalEstimates.Still
import ReciprocalSums.LocalEstimates.Pair
import ReciprocalSums.LocalEstimates.Anchors

/-! inline. -/
/-! A single dyadic class-invariant test for all labelled, differentiated
rows, including the reversed orientation.  No bound on the auxiliary
2-parts and no loss depending on the number of places are used. -/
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

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}

namespace Panel
variable (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p


theorem dyadic_face (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hq:2<q)
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I)
    (w:cutGroup χ) (hg:AtInertia 2 w.val)
    (hj:w.val (PrincipalTest.coordJ ιc o (PrincipalTest.std (2^(n+3)) A))=PrincipalTest.coordJ ιc o (PrincipalTest.std (2^(n+3)) A))
    (i:Labels₀) : move m w (faceRow o π ιc M m d D R y v s i) =
      faceRow o π ιc M m d D R y v s i := by
  have hs:Odd (code v s) := by
    induction s using Finset.induction_on with
    | empty => simp [code]
    | @insert j s hj ih =>
      rw [code_add v hj]
      exact ((hv.1 j).prime.odd_of_ne_two (hv.1 j).odd.ne').mul ih
  have hk:Odd (code v s*q):=hs.mul ((Fact.out:q.Prime).odd_of_ne_two hq.ne')
  unfold faceRow derived
  rw [((p.cubes hv i).abel s).product_move]
  exact congrArg (Derivative.product (indices v s))
    (PrincipalTest.dyadic_line o δ ho hχ ιc hd hu D (R.rep i.1.1) i.1.2
      (p.prim i 1).1 hk w hg hj M m d)

theorem dyadic (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hq:2<q)
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I)
    (he:χ b₀≠χ a₀) (c:Labels₀→Z)
    (w:cutGroup χ) (hg:AtInertia 2 w.val)
    (hj:w.val (PrincipalTest.coordJ ιc o (PrincipalTest.std (2^(n+3)) A))=PrincipalTest.coordJ ιc o (PrincipalTest.std (2^(n+3)) A)) :
    let T:=orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))
    ∀i,move m w (T i)=T i := by
  intro T i
  let X:=faceRow o π ιc M m d D R y v s
  have hfx:move m w (Integral.pile c X (-i))=Integral.pile c X (-i) := by
    unfold Integral.pile
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _=>?_
    split_ifs
    · exact p.dyadic_face ho hχ hd hu hq hv s w hg hj l
    exact map_zero _
  have hi:move m w⁻¹ (Integral.pile c X (-i))=Integral.pile c X (-i) := by
    exact ((congrArg (move m w⁻¹) hfx).symm).trans (by rw [←move_mul,inv_mul_cancel,move_one])
  change move m w (act m (a₀⁻¹*b₀) (Integral.pile c X (-i))) =
    act m (a₀⁻¹*b₀) (Integral.pile c X (-i))
  rw [(TwistedDescent.pile_reversed c (p.row_reversed hv s) (-i)).reverse
    (TwistedDescent.negative he) w,hi]

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! A single matrix pair compares the genuine negatively oriented
derivative to its predecessor in all coordinates. -/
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

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}


open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Evaluation
namespace Panel
variable (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p

theorem before_reversed (hv:AdmissibleSet m U τ r N B q a v)
    (s:Finset I) (i:I) (l:Labels₀) :
    TwistedDescent.Reversed χ (beforeRow o π ιc M m d D R y v s i l) := by
  intro g hg
  unfold beforeRow
  rw [((p.cubes hv l).abel (insert i s)).product_move,(p.cubes hv l).anti _ _ hg]

theorem compare_step {k₀:ℕ} {ε:ℚ} (sm:Sample k₀ ε m) (hτ:RealBase m U χ τ)
    (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hU:Uniform o ιc M m d (n+1) B₀) (hB:B₀≤B)
    (hv:AdmissibleSet m U τ r N B q a v) (ha:2≤a)
    (s:Finset I) (i:I) (hi:i∉s) [Fact (v i).q.Prime]
    (he:χ b₀≠χ a₀) (hb:Motion (cutGroup χ) b)
    (hγb:b ((v i).frob^2)=0) (hσb:b ((v i).inertia⁻¹).val=0)
    {Q Q':Z→Geom m} {zOld zNew:Γ ℚ→Z→Geom m}
    (hc:TwistedDescent χ b a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))) Q zOld)
    (hn:TwistedDescent χ b a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v (insert i s)))) Q' zNew) :
    ∃ (k:Type) (_:Field k) (_:CharP k (v i).q) (_:IsAlgClosed k)
      (ρ:ZI→+*k) (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m (v i).q k),
      Reduction m (v i).q ρ (v i).frob f ∧ Inertia ρ ((v i).inertia⁻¹).val ∧
      ∃ G H:ReciprocalSums.EllipticCurves.Evaluation.M ℤ,∀j,
        zOld ((v i).inertia⁻¹).val j=0 ∧ zNew ((v i).frob^2) j=0 ∧
        ∀u w:ReciprocalSums.EllipticCurves.Evaluation.V ℤ,ipoint U a u=zOld ((v i).frob^2) j →
          ipoint U a w=zNew ((v i).inertia⁻¹).val j → Reads U a G H u w := by
  obtain ⟨L,aux⟩:=hv.2.2.2 i
  obtain ⟨k,hk,hp,hc',ρ,f,red,hσ,hedge⟩:=p.same_residue ho hχ hU hB hv s i hi
  have hvσ:Inertia ρ ((v i).inertia⁻¹).val:=by
    intro x
    simpa only [Subgroup.coe_inv,smul_inv_smul] using (hσ ((v i).inertia.val⁻¹ • x)).symm
  have hy:=p.before_reversed hv s i
  rw [p.differentiated hv s i hi,TwistedDescent.mirror_row he c hy] at hn
  refine ⟨k,hk,hp,hc',ρ,f,red,hvσ,?_⟩
  refine TwistedDescent.reads_at sm hτ aux ha red hvσ hb hγb hσb hc hn ?_ ?_ ?_ ?_
  · intro j
    exact (TwistedDescent.pile_reversed c hy (-j)).mirror_coupled
      (TwistedDescent.negative he) aux.sign red
      (TwistedDescent.pile_coupled c (fun l=>(hedge l).2) (-j))
  · intro j
    exact (TwistedDescent.pile_reversed c (p.row_reversed hv s) (-j)).fixed_square
      (TwistedDescent.negative he) aux.sign
  · intro j
    exact (TwistedDescent.pile_reversed c hy (-j)).fixed_square
      (TwistedDescent.negative he) aux.sign
  intro j
  unfold orient
  rw [(TwistedDescent.pile_reversed c (p.row_reversed hv s) (-j)).reverse
    (TwistedDescent.negative he),inv_inv]
  apply congrArg (act m (a₀⁻¹*b₀))
  unfold Integral.pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _=>?_
  split_ifs
  · exact (hedge l).1
  exact map_zero _

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! inline. -/
/-! The initial row is exactly the original moving Kummer row times
4d. No class-number factor or degree of a split tower enters. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid.TwistedDescent
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.TateImage
open scoped Classical
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {P Q:I→Geom m} {U:Axes (Geom m)} {τ:Γ ℚ}
theorem anchored (h:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (ha:∀j,AbelianAt χ (P j)) (hq:∀j,(2:ℕ)^e • Q j=P j)
    (hf:∀g:cutGroup χ,∀j,move m g (P (j+b g.val))=P j) :
    TwistedDescent χ b e P Q (fun g j=>(4:ℕ) • shiftedPair m b Q g j) := by
  refine ⟨?_,hq,ha,fun g j=>⟨0,abelian_zero χ,by rw [hf,sub_self,smul_zero]⟩,?_⟩
  · have he : (fun g j=>(4:ℕ) • shiftedPair m b Q g j)=
        shiftedPair m b (fun j=>(4:ℕ) • Q j) := by
      funext g j
      change (4:ℕ) • (actHom m g (Q (j+b g))-Q j)=
        actHom m g ((4:ℕ) • Q (j+b g))-(4:ℕ) • Q j
      rw [smul_sub,map_nsmul]
    rw [he]
    refine pair_thread hb _ ?_
    intro g hg j
    let t : cutGroup χ:=⟨g,hg⟩
    change move m t ((2:ℕ)^e • (4:ℕ) • Q (j+b t.val))=(2:ℕ)^e • (4:ℕ) • Q j
    rw [smul_comm,smul_comm (2^e:ℕ),hq,hq,map_nsmul,hf]
  intro g j C hc he
  rw [hf,sub_self] at he
  have hh: (4:ℕ) • C=0:=h.torsion_exponent (n:=e) he hc
  rw [smul_sub (4:ℕ) _ C,hh,sub_zero]
  rfl
end ReciprocalSums.DescentCohomology.Braid.TwistedDescent
end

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

variable {y:(Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}


namespace Panel
variable (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p

theorem origin_eq (v:I→Derivative.Place χ) (c:Labels₀→Z) (j:Z) :
    Integral.pile c (faceRow o π ιc M m d D R y v ∅) j =
      d • Integral.pile c (Angle.raised ιc M m 1 o π R P D) j := by
  unfold Integral.pile
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _=>?_
  split_ifs
  · rw [p.base_row,Angle.raised,one_smul]
  exact (smul_zero _).symm

theorem origin (hv:AdmissibleSet m U τ r N B q a v)
    (he:χ b₀≠χ a₀) (hd:Base m U χ τ) (hb:Motion (cutGroup χ) (-b))
    {Q:Z→Geom m}
    (hq:∀j,(2:ℕ)^a • Q j=Integral.pile c (Angle.raised ιc M m 1 o π R P D) j)
    (hp:∀g:cutGroup χ,∀j,move m g (Integral.pile c (Angle.raised ιc M m 1 o π R P D) j)=
      Integral.pile c (Angle.raised ιc M m 1 o π R P D) (j+b g.val)) :
    TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v ∅)))
      (fun j=>d • orient m a₀ b₀ Q j)
      (fun g j=>(4:ℕ) • d • shiftedPair m (-b) (orient m a₀ b₀ Q) g j) := by
  have hs : (fun g j=>(4:ℕ) • d • shiftedPair m (-b) (orient m a₀ b₀ Q) g j)=
      (fun g j=>(4:ℕ) • shiftedPair m (-b) (fun j=>d • orient m a₀ b₀ Q j) g j) := by
    funext g j
    change (4:ℕ) • d • (actHom m g _ - _)=(4:ℕ) • (actHom m g (d • _) - d • _)
    rw [smul_sub,map_zsmul]
  rw [hs]
  refine TwistedDescent.anchored hd hb
    (fun j=>TwistedDescent.pull_abel (TwistedDescent.pile_abelian c
      (p.row_abel hv ∅) (-j)) (a₀⁻¹*b₀)) ?_ ?_
  · intro j
    change (2:ℕ)^a • d • actHom m (a₀⁻¹*b₀) (Q (-j)) =
      actHom m (a₀⁻¹*b₀) (Integral.pile c (faceRow o π ιc M m d D R y v ∅) (-j))
    rw [smul_comm,←map_nsmul,hq,p.origin_eq,map_zsmul]
  intro g j
  have hi:b (g⁻¹).val=(-b) g.val := by
    have hi:=hb.plus _ (g⁻¹).property _ g.property
    rw [←Subgroup.coe_mul,inv_mul_cancel,Subgroup.coe_one,hb.id,Pi.neg_apply,Pi.neg_apply] at hi
    exact neg_injective (eq_neg_of_add_eq_zero_left hi.symm)
  unfold orient
  rw [(TwistedDescent.pile_reversed c (p.row_reversed hv ∅) _).reverse
    (TwistedDescent.negative he),p.origin_eq,map_zsmul,hp,hi,
    show -(j+(-b) g.val)+(-b) g.val= -j by abel,p.origin_eq]

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
