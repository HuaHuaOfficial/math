import ReciprocalSums.LevelStructures.CrossKAllowance
import ReciprocalSums.PrincipalSeries.Mirror

/-! Actual locked coordinates on one fibre give a genuine history and retain it for every future switch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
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

open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Fibre Reps Split)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral (pile)
open ReciprocalSums.EllipticCurves.Derivative (indices)
open ReciprocalSums.EllipticCurves.TateImage (squareAt reflect_val)
open ReciprocalSums.Frobenius (AtInertia)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open scoped Classical nonZeroDivisors Topology
open ReciprocalSums.DescentCohomology.Braid (Reflects roll roll_value roll_motion roll_reflects)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (coord₂ Locked)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest (coordJ std)
variable {A:Type} [CommRing A] {r n N q:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
  {τ:Γ ℚ} {U:Axes (Geom α β)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact q.Prime]
  {δ:DyadicAt r π} {D:Fibre δ.e o (n+1)} {R:Reps A N q} {P:Split A q}
  {K:Type} [CommGroup K] {Δ:Distribution χ K} {I:Type} {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ}

local notation "Labels₀" => ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1)×(ZMod q)ˣ

variable {y:(ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1) × (ZMod q)ˣ)→A} {Z:Type} [AddCommGroup Z]
  {b:Γ ℚ→Z} {c:(ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A (n+1) × (ZMod q)ˣ)→Z}
  {a₀ b₀:Γ ℚ}


open ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens
open scoped ReciprocalSums.EllipticCurves.Center.System

namespace Panel
variable {S:Finset ℕ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
  {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height q)} {t:cutGroup χ} {u:ℤ_[2]ˣ}

theorem square_zero (ht:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (h:Reflects χ b) (g:Γ ℚ) (hg:χ g= -1) : b (g^2)=0 := by
  have ht':τ∉cutGroup χ:=by
    intro hτ
    have he:χ τ=1:=hτ
    exact (show (-1:ℤˣ)≠1 by decide) (ht.outside.symm.trans he)
  let x:=τ⁻¹*g
  have hx:x∈cutGroup χ:=by
    change χ (τ⁻¹*g)=1
    rw [map_mul,map_inv,ht.outside,hg,inv_mul_cancel]
  have hy:τ*x*τ⁻¹∈cutGroup χ:=by
    change χ (τ*x*τ⁻¹)=1
    rw [map_mul,map_mul,map_inv,show χ x=1 from hx,mul_one,mul_inv_cancel]
  have ht₂:τ⁻¹=τ:=inv_eq_of_mul_eq_one_right (by rw [←sq,ht.order])
  have he:g^2=(τ*x*τ⁻¹)*x:=by
    unfold x
    rw [mul_inv_cancel_left,mul_assoc,←mul_assoc τ⁻¹,ht₂,←sq,ht.order,one_mul,sq]
  rw [he,hb.plus _ hy _ hx,h _ ht' _ hx,neg_add_cancel]

theorem roll_quiet (ht:Base α β U χ τ) (hθ:Visible (cutGroup χ) S θ)
    (hψ:Signed q t ψ) (u:ℤ_[2]ˣ) (hh:n+1≤ReciprocalSums.RayClassGroups.height q) :
    Quiet χ q (-roll θ q ψ u n) := by
  refine ⟨?_,?_⟩
  · intro g hg
    exact (congrArg Neg.neg (square_zero ht (roll_motion hθ.1 hψ.1 u hh)
      (roll_reflects hθ hψ u n) g hg)).trans neg_zero
  intro ℓ hℓ ho he g hg
  have hD:¬ℓ∣2:=Nat.not_dvd_of_pos_of_lt (by decide) ho
  have ht':θ g=1:=hθ.2.2.2.1 g ⟨g.property,ℓ,hℓ.out,hD,hg⟩
  obtain ⟨J,hJ,hc,hi⟩:=hg
  have hJq:(q:ZI)∉J:=by
    intro hq
    have hz: (q:ZI ⧸ J)=0:=by
      rw [←map_natCast (Ideal.Quotient.mk J),Ideal.Quotient.eq_zero_iff_mem]
      exact hq
    exact he ((Nat.prime_dvd_prime_iff_eq hℓ.out (Fact.out:q.Prime)).mp
      ((CharP.cast_eq_zero_iff _ ℓ _).mp hz))
  have hψ':ψ g=1:=hψ.2.2.1 g ⟨J,hJ,hJq,hi⟩
  rw [Pi.neg_apply,roll_value u n _ g.property]
  change -(PadicInt.toZModPow (n+1) (u.val*(θ g).toAdd),(ψ g).toAdd)=_
  rw [ht',hψ']
  simp

section
variable
  {l:(ZMod q)ˣ→*Digit (ReciprocalSums.RayClassGroups.height q)}
  {a':ClassGroup A→ZMod (2^ReciprocalSums.RayClassGroups.height q)} {z:ClassGroup A→ℤ_[2]}

theorem table_input (p:Panel o π ιc M α β d δ D R P U τ Δ B y)
    (ht:RealBase α β U χ τ) (hθ:Visible (cutGroup χ) S θ) (hψ:Signed q t ψ)
    (hh:n+1≤ReciprocalSums.RayClassGroups.height q) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hU:Uniform o ιc M α β d (n+1) B₀) (hB:B₀≤B) (he:χ b₀≠χ a₀)
    (hcoord:∀g:cutGroup χ, Locked o π R P ιc D l a' z g
      (((ReciprocalSums.OnePlace.scale u.val).comp θ) g).toAdd (ψ g).toAdd) :
    Input p a₀ b₀ (coord₂ l a' z) (roll θ q ψ u n) := by
  refine ⟨ht,he,ho,hχ,⟨B₀,hU,hB⟩,(roll_motion hθ.1 hψ.1 u hh).backwards,
    roll_quiet ht.toBase hθ hψ u hh,?_⟩
  intro g
  obtain ⟨σ,hσ⟩:=hcoord g
  refine ⟨σ,fun i=>⟨?_,(hσ i).2⟩⟩
  rw [roll_value u n _ g.property]
  exact (hσ i).1

theorem table_start {p:Panel o π ιc M α β d δ D R P U τ Δ B y}
    (h:Input p a₀ b₀ (coord₂ l a' z) (roll θ q ψ u n))
    {Q:Address n (ReciprocalSums.RayClassGroups.height q)→Geom α β}
    (hq:∀j,(2:ℕ)^a • Q j=pile (coord₂ l a' z)
      (Angle.raised ιc M α β 1 o π R P D) j) :
    History p a₀ b₀ (coord₂ l a' z) (roll θ q ψ u n) a
      (fun i:Empty=>(Empty.elim i:ReciprocalSums.EllipticCurves.Derivative.Place χ))
      (fun g j=>(4:ℕ) • d • shiftedPair α β (-roll θ q ψ u n) (orient α β a₀ b₀ Q) g j) := by
  apply h.first hq
  intro g j
  obtain ⟨σ,hσ⟩:=h.shape g
  unfold pile
  rw [map_sum]
  conv_rhs => rw [←Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [(hσ i).1,add_left_inj]
  split_ifs
  · simp only [Angle.raised,one_smul]
    exact move_value M α β (hσ i).2
  exact map_zero _

end


variable [Fintype I]
  {p:Panel o π ιc M α β d δ D R P U τ Δ B y}
  {z:Γ ℚ→Z→Geom α β} {Good:(Z→Geom α β)→Prop}

theorem History.stage (hh:History p a₀ b₀ c b a v z) (h:Input p a₀ b₀ c b)
    (sm:RadicalFrame α β) (ha:2≤a) (hQ:2<q) (hQN:¬q∣N)
    (hd:2∣N) (hodd:Odd (Fintype.card (ClassGroup A)))
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hgood:∀T:Z→Geom α β,(∀w:cutGroup χ,AtInertia 2 w.val→
      w.val (coordJ ιc o (std (2^(n+3)) A))=coordJ ιc o (std (2^(n+3)) A)→
      ∀i,move α β w (T i)=T i)→Good T) :
    Stage U τ r a q b Good v z := by
  refine ⟨(fun H _ u w=>History p a₀ b₀ c b a u w),hh,?_⟩
  intro H _ u w hw
  change History p a₀ b₀ c b a u w at hw
  refine ⟨⟨?_,hw.squares,hw.valid.2.2.2,?_,?_,hw.valid.2.2.1⟩,hw.probe h sm ha hQ hQN⟩
  · obtain ⟨Q,hQ',hfix⟩:=hw.ordinary h hd hodd
    exact ⟨_,Q,hQ',hgood _ (p.dyadic h.residue h.cut hd hu hQ hw.valid
      Finset.univ h.sign c),hfix⟩
  · intro j
    simpa only [Pi.neg_apply,neg_eq_zero] using h.quiet.at_place hw.valid j
  intro j he
  exact (hw.valid.2.1 j q Fact.out dvd_rfl).2.2 (dvd_of_eq he)

end Panel

end ReciprocalSums.CrossPrime.Triad
end
