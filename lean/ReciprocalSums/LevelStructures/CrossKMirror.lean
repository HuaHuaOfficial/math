import ReciprocalSums.Cohomology.CrossMTwisted
import ReciprocalSums.LevelStructures.CrossKPanel
import ReciprocalSums.Cohomology.CrossMOrient

/-! Transport the true derived point rows through the opposite character coset; no rational model change is used. -/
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
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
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
open Filter
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {α β:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {J:Type} [Fintype J] {c:J→I} {X:J→Geom α β} {a₀ b₀:Γ ℚ}
  {U:Axes (Geom α β)} {τ:Γ ℚ}

namespace TwistedDescent


variable {t:Γ ℚ} {P:Geom α β}

def Reversed (χ:Quad ℚ) (P:Geom α β) : Prop :=
  ∀g:Γ ℚ,χ g= -1 → move α β (squareAt χ g) P=P

theorem negative (h:χ b₀≠χ a₀) : χ (a₀⁻¹*b₀)= -1 := by
  apply (Int.units_eq_one_or _).resolve_left
  rw [map_mul,map_inv,inv_mul_eq_one]
  exact Ne.symm h

theorem pull_abel (h:AbelianAt χ P) (t:Γ ℚ) : AbelianAt χ (G5.CTSk.act (stable α β) t P) := by
  let φ:cutGroup χ→*cutGroup χ := (ReciprocalSums.EllipticCurves.TateImage.reflect χ t⁻¹).toMonoidHom
  have hc:Continuous φ := by
    apply Continuous.subtype_mk
    change Continuous (fun g:cutGroup χ=>(ReciprocalSums.EllipticCurves.TateImage.reflect χ t⁻¹ g).val)
    simp only [reflect_val]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  let N:Subgroup (cutGroup χ) := (commutator (cutGroup χ)).topologicalClosure
  have hm:N≤N.comap φ:= by
    apply Subgroup.topologicalClosure_minimal
    · rw [←Subgroup.map_le_iff_le_comap,map_commutator_eq]
      exact (Subgroup.commutator_mono le_top le_top).trans
        (Subgroup.le_topologicalClosure (commutator (cutGroup χ)))
    exact (Subgroup.isClosed_topologicalClosure _).preimage hc
  intro g hg
  have hi:=h (φ g) (hm hg)
  change G5.CTSk.act (stable α β) (ReciprocalSums.EllipticCurves.TateImage.reflect χ t⁻¹ g).val P=P at hi
  change G5.CTSk.act (stable α β) g.val (G5.CTSk.act (stable α β) t P) = _
  rw [reflect_val,inv_inv] at hi
  rw [←G5.CTSk.act_mul,show g.val*t=t*(t⁻¹*g.val*t) by group,G5.CTSk.act_mul,hi]

theorem Reversed.inverse_eq (h:Reversed χ P) (ht:χ t= -1) :
    G5.CTSk.act (stable α β) t⁻¹ P=G5.CTSk.act (stable α β) t P := by
  have he:=h t ht
  change G5.CTSk.act (stable α β) (t^2) P=P at he
  calc
    _ = G5.CTSk.act (stable α β) t⁻¹ (G5.CTSk.act (stable α β) (t^2) P) := congrArg (G5.CTSk.act (stable α β) t⁻¹) he.symm
    _ = _ := by rw [←G5.CTSk.act_mul,show t⁻¹*t^2=t by group]

theorem Reversed.reverse (h:Reversed χ P) (ht:χ t= -1) (g:cutGroup χ) :
    move α β g (G5.CTSk.act (stable α β) t P) = G5.CTSk.act (stable α β) t (move α β g⁻¹ P) := by
  have hn:χ (g.val*t⁻¹)= -1 := by
    rw [map_mul,map_inv,show χ g.val=1 from g.property,ht,one_mul];simp
  change G5.CTSk.act (stable α β) g.val (G5.CTSk.act (stable α β) t P) = G5.CTSk.act (stable α β) t (G5.CTSk.act (stable α β) g.val⁻¹ P)
  rw [←h.inverse_eq ht,←G5.CTSk.act_mul,←h.inverse_eq hn,mul_inv_rev,inv_inv,G5.CTSk.act_mul]

theorem pile_reversed (c:J→I) (h:∀i,Reversed χ (X i)) (j:I) :
    Reversed χ (pile c X j) := by
  intro g hg
  unfold pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact h i g hg
  exact map_zero _

theorem Carries.descend_negative (hc:Carries χ b e c X) (h:∀i,AbelianAt χ (X i))
    (hr:∀i,Reversed χ (X i)) (hs:χ b₀≠χ a₀) (d:Base α β U χ τ)
    (hb:Motion (cutGroup χ) (-b)) {Q:I→Geom α β}
    (hq:∀j,(2:ℕ)^e • Q j=orient α β a₀ b₀ (pile c X) j) :
    ∃z:Γ ℚ→I→Geom α β,TwistedDescent χ (-b) e (orient α β a₀ b₀ (pile c X)) Q z := by
  refine descend_at d hb (fun j=>pull_abel (pile_abelian c h (-j)) (a₀⁻¹*b₀)) hq ?_
  intro g j
  have hi:b (g⁻¹).val=(-b) g.val := by
    have hi:=hb.plus _ (g⁻¹).property _ g.property
    rw [←Subgroup.coe_mul,inv_mul_cancel,Subgroup.coe_one,hb.id,Pi.neg_apply,Pi.neg_apply] at hi
    exact neg_injective (eq_neg_of_add_eq_zero_left hi.symm)
  let l:= -(j+(-b) g.val)
  obtain ⟨A,ha,he⟩:=hc.total g⁻¹ l
  refine ⟨G5.CTSk.actHom (stable α β) (a₀⁻¹*b₀) A,pull_abel ha _,?_⟩
  rw [←map_nsmul,he,hi,show l+(-b) g.val= -j by dsimp [l];abel,map_sub]
  change G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (move α β g⁻¹ (pile c X l)) - _ =
    move α β g (G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (pile c X l)) - _
  rw [(pile_reversed c hr l).reverse (negative hs)]
  rfl

end TwistedDescent

end ReciprocalSums.CrossPrime.Triad
end
