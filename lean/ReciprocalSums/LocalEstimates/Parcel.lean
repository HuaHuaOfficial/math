import ReciprocalSums.LocalEstimates.Twisted
import ReciprocalSums.Diophantine.Cube
import ReciprocalSums.Descent.SplitPrimes.Cocycle

/-! Make the descent on the actual split-dyadic address space, without a
deck trace or rescaling by its order.  The same individual corrections can
be summed after orienting at the chosen two independent embeddings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.TateImage Filter
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {J:Type} [Fintype J] {c:J→I} {X:J→Geom m} {a₀ b₀:Γ ℚ}
  {U:Axes (Geom m)} {τ:Γ ℚ}

namespace TwistedDescent

def Carries (χ:Quad ℚ) (b:Γ ℚ→I) (e:ℕ) (c:J→I) (X:J→Geom m) :=
  ∀g:cutGroup χ,∃σ:Equiv.Perm J,∀i,c (σ i)=c i+b g.val ∧
    ∃A,AbelianAt χ A ∧ (2^e:ℕ) • A=move m g (X i)-X (σ i)

theorem pile_abelian (c:J→I) (h:∀i,AbelianAt χ (X i)) (j:I) :
    AbelianAt χ (Integral.pile c X j) := by
  intro g hg
  unfold Integral.pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact h i g hg
  exact map_zero _

theorem Carries.total (hc:Carries χ b e c X) (g:cutGroup χ) (j:I) :
    ∃A,AbelianAt χ A ∧ (2^e:ℕ) • A =
      move m g (Integral.pile c X j)-Integral.pile c X (j+b g.val) := by
  obtain ⟨σ,hs⟩:=hc g
  choose A hA using fun i=>(hs i).2
  refine ⟨Integral.pile c A j,pile_abelian c (fun i=>(hA i).1) _,?_⟩
  unfold Integral.pile
  rw [map_sum,Finset.smul_sum,
    ←Equiv.sum_comp σ (fun i=>if c i=j+b g.val then X i else 0),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [(hs i).1,add_left_inj]
  split_ifs
  · exact (hA i).2
  simp

theorem Carries.orient_all (hc:Carries χ b e c X) (h:∀i,AbelianAt χ (X i))
    (hs:χ b₀=χ a₀) :
    let P := orient m a₀ b₀ (Integral.pile c X)
    (∀j,AbelianAt χ (P j)) ∧
    ∀g:cutGroup χ,∀j,∃A,AbelianAt χ A ∧ (2^e:ℕ) • A =
      move m g (P (j+b g.val))-P j := by
  let t:cutGroup χ:=⟨a₀⁻¹*b₀,by
    change χ (a₀⁻¹*b₀)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]⟩
  refine ⟨fun j=>(pile_abelian c h (-j)).transport t,?_⟩
  intro g j
  obtain ⟨A,ha,he⟩:=hc.total g (-(j+b g.val))
  refine ⟨move m t A,ha.transport t,?_⟩
  rw [←map_nsmul,he,show -(j+b g.val)+b g.val= -j by abel,map_sub]
  rw [(pile_abelian c h _).commute t g]
  rfl

theorem Carries.descend (hc:Carries χ b e c X) (h:∀i,AbelianAt χ (X i))
    (hs:χ b₀=χ a₀) (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    {Q:I→Geom m} (hq:∀j,(2:ℕ)^e • Q j=orient m a₀ b₀ (Integral.pile c X) j) :
    ∃z:Γ ℚ→I→Geom m,TwistedDescent χ b e (orient m a₀ b₀ (Integral.pile c X)) Q z :=
  descend_at d hb (hc.orient_all h hs).1 hq (hc.orient_all h hs).2

theorem orient_fixed (h:∀i,AbelianAt χ (X i)) (hs:χ b₀=χ a₀)
    (g:cutGroup χ) (hg:∀i,move m g (X i)=X i) (c:J→I) (j:I) :
    move m g (orient m a₀ b₀ (Integral.pile c X) j) = orient m a₀ b₀ (Integral.pile c X) j := by
  let t:cutGroup χ:=⟨a₀⁻¹*b₀,by
    change χ (a₀⁻¹*b₀)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]⟩
  change move m g (move m t (Integral.pile c X (-j)))=move m t _
  rw [(pile_abelian c h _).commute g t]
  apply congrArg (move m t)
  unfold Integral.pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact hg i
  exact map_zero _

end TwistedDescent
end ReciprocalSums.DescentCohomology.Braid
end
