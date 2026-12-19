import ReciprocalSums.LocalEstimates.Panel
import ReciprocalSums.LocalEstimates.Mirror
import ReciprocalSums.LocalEstimates.Unram

/-! No exclusions at primes in the fixed level. The odd exponent is the
same class number for all labels, all faces and all unramified arguments. -/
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
variable [Module.Free ℤ A] {ℓ:ℕ} [Fact ℓ.Prime]
  (p:Panel o π ιc M m d δ D R P U τ Δ B y)
include p

theorem row_reversed (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I) (i:Labels₀) :
    TwistedDescent.Reversed χ (faceRow o π ιc M m d D R y v s i) := by
  intro t ht
  unfold faceRow derived
  rw [((p.cubes hv i).abel s).product_move,(p.cubes hv i).anti s _ ht]

theorem row_negative (hv:AdmissibleSet m U τ r N B q a v)
    (hs:∀g:cutGroup χ,∃σ:Equiv.Perm Labels₀,∀i, c (σ i)=c i+b g.val ∧
      g.val.toRingHom ∘ liftJ ιc (point π o (Angle.deep D R P i))=
        liftJ ιc (point π o (Angle.deep D R P (σ i)))) (s:Finset I)
    (he:χ b₀≠χ a₀) (hd:Base m U χ τ) (hb:Motion (cutGroup χ) (-b))
    (Q:Z→Geom m)
    (hq:∀j,(2:ℕ)^a • Q j =
      orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s)) j) :
    ∃z:Γ ℚ→Z→Geom m,TwistedDescent χ (-b) a
      (orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))) Q z :=
  (p.row_carries hv hs s).descend_negative (p.row_abel hv s) (p.row_reversed hv s) he hd hb hq


theorem fixed_face (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N)
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I)
    (hℓ:2<ℓ) (hq:¬ℓ∣q) (hs:∀i∈s,¬ℓ∣(v i).q)
    (g:cutGroup χ) (hg:AtInertia ℓ g.val) (i:Labels₀) :
    move m (g^Fintype.card (ClassGroup A)) (faceRow o π ιc M m d D R y v s i) =
      faceRow o π ιc M m d D R y v s i := by
  have hk:0<code v s*q:=Nat.mul_pos (code_pos hv.1 s) (Fact.out:q.Prime).pos
  have hc:¬ℓ∣code v s*q:=by
    intro hl
    obtain h|h := (Fact.out:ℓ.Prime).dvd_mul.mp hl
    · obtain ⟨j,hj,hj'⟩:=((Fact.out:ℓ.Prime).prime.dvd_finsetProd_iff (fun i=>(v i).q)).mp h
      exact hs j hj hj'
    exact hq h
  unfold faceRow derived
  rw [((p.cubes hv i).abel s).product_move]
  exact congrArg (Derivative.product (indices v s))
    (PrincipalTest.stationary_line o δ ho hχ ιc hd D (R.rep i.1.1) i.1.2
      (p.prim i 1).1 hk hc hℓ g hg M m d)

theorem odd_off (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N)
    (hodd:Odd (Fintype.card (ClassGroup A)))
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I)
    (he:χ b₀≠χ a₀) (c:Labels₀→Z) (hℓ:2<ℓ) (hq:¬ℓ∣q) (hs:∀i∈s,¬ℓ∣(v i).q) :
    let T:=orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))
    ∀g:cutGroup χ,AtInertia ℓ g.val → ∀i,∃n:ℕ,Odd n ∧ move m (g^n) (T i)=T i := by
  intro T g hg i
  refine ⟨Fintype.card (ClassGroup A),hodd,?_⟩
  let G:=g^Fintype.card (ClassGroup A)
  let X:=faceRow o π ιc M m d D R y v s
  have hfx:move m G (Integral.pile c X (-i))=Integral.pile c X (-i) := by
    unfold Integral.pile
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _=>?_
    split_ifs
    · exact p.fixed_face ho hχ hd hv s hℓ hq hs g hg l
    exact map_zero _
  have hi:move m G⁻¹ (Integral.pile c X (-i))=Integral.pile c X (-i) := by
    exact ((congrArg (move m G⁻¹) hfx).symm).trans (by rw [←move_mul,inv_mul_cancel,move_one])
  change move m G (act m (a₀⁻¹*b₀) (Integral.pile c X (-i))) =
    act m (a₀⁻¹*b₀) (Integral.pile c X (-i))
  rw [(TwistedDescent.pile_reversed c (p.row_reversed hv s) (-i)).reverse
    (TwistedDescent.negative he) G,hi]

theorem off_support (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ) (hd:2∣N)
    (hodd:Odd (Fintype.card (ClassGroup A)))
    (hv:AdmissibleSet m U τ r N B q a v) (s:Finset I)
    (he:χ b₀≠χ a₀) (c:Labels₀→Z) :
    let T:=orient m a₀ b₀ (Integral.pile c (faceRow o π ιc M m d D R y v s))
    ∀l:ℕ,∀[Fact l.Prime],l≠2 → l≠q → l∉s.image (fun i=>(v i).q) →
      ∀g:cutGroup χ,AtInertia l g.val → ∀i,∃n:ℕ,Odd n ∧ move m (g^n) (T i)=T i := by
  intro T l hl h2 hq hs
  refine p.odd_off ho hχ hd hodd hv s he c (lt_of_le_of_ne hl.out.two_le h2.symm)
    (fun h=>hq ((Nat.prime_dvd_prime_iff_eq hl.out (Fact.out:q.Prime)).mp h)) ?_
  intro j hj h
  exact hs (Finset.mem_image.mpr ⟨j,hj,
    ((Nat.prime_dvd_prime_iff_eq hl.out (hv.1 j).prime).mp h).symm⟩)

end Panel
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
