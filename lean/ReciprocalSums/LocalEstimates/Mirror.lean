import ReciprocalSums.LocalEstimates.Parcel

/-! Transport through an arbitrary point of the negative χ-coset, without
changing the chosen Frobenius.  The inverse action applies to the CM
points, not to arbitrary choices of abelian division points. -/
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


variable {t:Γ ℚ} {P:Geom m}

def Reversed (χ:Quad ℚ) (P:Geom m) : Prop :=
  ∀g:Γ ℚ,χ g= -1 → move m (squareAt χ g) P=P

theorem negative (h:χ b₀≠χ a₀) : χ (a₀⁻¹*b₀)= -1 := by
  apply (Int.units_eq_one_or _).resolve_left
  rw [map_mul,map_inv,inv_mul_eq_one]
  exact Ne.symm h

theorem pull_abel (h:AbelianAt χ P) (t:Γ ℚ) : AbelianAt χ (act m t P) := by
  let φ:cutGroup χ→*cutGroup χ := (TateImage.reflect χ t⁻¹).toMonoidHom
  have hc:Continuous φ := by
    apply Continuous.subtype_mk
    change Continuous (fun g:cutGroup χ=>(TateImage.reflect χ t⁻¹ g).val)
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
  change act m (TateImage.reflect χ t⁻¹ g).val P=P at hi
  change act m g.val (act m t P) = _
  rw [reflect_val,inv_inv] at hi
  rw [←act_mul,show g.val*t=t*(t⁻¹*g.val*t) by group,act_mul,hi]

theorem Reversed.inverse_eq (h:Reversed χ P) (ht:χ t= -1) :
    act m t⁻¹ P=act m t P := by
  have he:=h t ht
  change act m (t^2) P=P at he
  calc
    _ = act m t⁻¹ (act m (t^2) P) := congrArg (act m t⁻¹) he.symm
    _ = _ := by rw [←act_mul,show t⁻¹*t^2=t by group]

theorem Reversed.reverse (h:Reversed χ P) (ht:χ t= -1) (g:cutGroup χ) :
    move m g (act m t P) = act m t (move m g⁻¹ P) := by
  have hn:χ (g.val*t⁻¹)= -1 := by
    rw [map_mul,map_inv,show χ g.val=1 from g.property,ht,one_mul];simp
  change act m g.val (act m t P) = act m t (act m g.val⁻¹ P)
  rw [←h.inverse_eq ht,←act_mul,←h.inverse_eq hn,mul_inv_rev,inv_inv,act_mul]

theorem pile_reversed (c:J→I) (h:∀i,Reversed χ (X i)) (j:I) :
    Reversed χ (Integral.pile c X j) := by
  intro g hg
  unfold Integral.pile
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact h i g hg
  exact map_zero _

theorem Carries.descend_negative (hc:Carries χ b e c X) (h:∀i,AbelianAt χ (X i))
    (hr:∀i,Reversed χ (X i)) (hs:χ b₀≠χ a₀) (d:Base m U χ τ)
    (hb:Motion (cutGroup χ) (-b)) {Q:I→Geom m}
    (hq:∀j,(2:ℕ)^e • Q j=orient m a₀ b₀ (Integral.pile c X) j) :
    ∃z:Γ ℚ→I→Geom m,TwistedDescent χ (-b) e (orient m a₀ b₀ (Integral.pile c X)) Q z := by
  refine descend_at d hb (fun j=>pull_abel (pile_abelian c h (-j)) (a₀⁻¹*b₀)) hq ?_
  intro g j
  have hi:b (g⁻¹).val=(-b) g.val := by
    have hi:=hb.plus _ (g⁻¹).property _ g.property
    rw [←Subgroup.coe_mul,inv_mul_cancel,Subgroup.coe_one,hb.id,Pi.neg_apply,Pi.neg_apply] at hi
    exact neg_injective (eq_neg_of_add_eq_zero_left hi.symm)
  let l:= -(j+(-b) g.val)
  obtain ⟨A,ha,he⟩:=hc.total g⁻¹ l
  refine ⟨actHom m (a₀⁻¹*b₀) A,pull_abel ha _,?_⟩
  rw [←map_nsmul,he,hi,show l+(-b) g.val= -j by dsimp [l];abel,map_sub]
  change act m (a₀⁻¹*b₀) (move m g⁻¹ (Integral.pile c X l)) - _ =
    move m g (act m (a₀⁻¹*b₀) (Integral.pile c X l)) - _
  rw [(pile_reversed c hr l).reverse (negative hs)]
  rfl

end TwistedDescent
end ReciprocalSums.DescentCohomology.Braid
end
