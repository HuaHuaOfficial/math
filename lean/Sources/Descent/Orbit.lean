import ReceiverFinite

/-! Descent of a *finite-level* obstruction certificate over an arbitrary
finite-index subgroup of the quadratic Galois group. No normality, splitting
of the extension, or division in the elliptic curve group is used. -/

noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ} {D : System}

/-- The restriction of the geometric cohomology class to U is zero.
The (integral) primary Selmer class need not be zero there. -/
def OnSubgroup (f : D.hcycles χ) (U : Subgroup χ.ker) : Prop :=
  ∃ R : D.A, ∀ g : χ.ker, g ∈ U → D.ρ g.val R - R = f.val g.val

/-- Restriction-corestriction, proved on actual affine orbits. -/
theorem orbit_descent {f : D.hcycles χ} {U : Subgroup χ.ker} [U.FiniteIndex]
    (hs : OnSubgroup f U) :
    ∃ P : D.A, D.hdiff χ P = U.index • f.val := by
  obtain ⟨R,hR⟩ := hs
  let _ := Fintype.ofFinite (χ.ker ⧸ U)
  let a (g : χ.ker) := D.ρ g.val R - f.val g.val
  have ha (g t : χ.ker) : D.ρ g.val (a t) = a (g*t) + f.val g.val := by
    unfold a
    rw [Subgroup.coe_mul,D.mul,map_sub,f.property.2.1 _ _ g.property t.property]
    abel
  let p (x : χ.ker ⧸ U) := a x.out
  have hp (g : χ.ker) : p (QuotientGroup.mk g) = a g := by
    obtain ⟨t,ht⟩ := QuotientGroup.mk_out_eq_mul (s:=U) g
    have ht' : a t.val = R := by
      unfold a
      rw [←hR _ t.property]
      abel
    unfold p
    rw [ht]
    apply add_right_cancel (b:=f.val g.val)
    rw [←ha,ht']
    unfold a
    abel
  have hgp (g : χ.ker) (x : χ.ker ⧸ U) :
      D.ρ g.val (p x) = p (g • x) + f.val g.val := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective x
    change D.ρ g.val (p (QuotientGroup.mk t)) =
      p (QuotientGroup.mk (g*t)) + f.val g.val
    rw [hp,hp,ha]
  refine ⟨∑ x, p x, ?_⟩
  funext τ
  rw [D.hdiff_apply,Pi.smul_apply]
  by_cases ht : χ τ = 1
  · let g : χ.ker := ⟨τ,ht⟩
    rw [ite_eq_left ht,map_sum]
    change (∑ x, D.ρ g.val (p x)) - _ = _ • f.val g.val
    simp_rw [hgp]
    have he : (∑ x, p (g • x)) = ∑ x, p x :=
      Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (χ.ker ⧸ U)) p
    rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,
      Subgroup.index, Nat.card_eq_fintype_card]
    abel
  rw [ite_eq_right ht,f.property.1 _ ht,smul_zero]

theorem splits_of_subgroup {f : D.hcycles χ} {U : Subgroup χ.ker} [U.FiniteIndex]
    (hs : OnSubgroup f U) :
    Splits D χ (U.index • D.hcls χ f) := by
  obtain ⟨P,hP⟩ := orbit_descent hs
  rw [←map_nsmul,splits_rep]
  exact ⟨P,hP⟩

theorem test_of_subgroup {f : (ordinary m).hcycles χ} {U : Subgroup χ.ker}
    [U.FiniteIndex] (hs : OnSubgroup f U)
    (hnd : U.index • (ordinary m).hcls χ f ≠ 0) : Test m χ :=
  ⟨_,hnd,splits_of_subgroup hs⟩

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.orbit_descent
#print axioms DotsCurve.Center.Receiver.splits_of_subgroup
#print axioms DotsCurve.Center.Receiver.test_of_subgroup
