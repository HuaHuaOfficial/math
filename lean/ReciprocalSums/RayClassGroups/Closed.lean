import ReciprocalSums.RayClassGroups.Ratio

/-!
# Quadratic characters on closed absolute subgroups

The subgroup may be a single absolute inertia group. Only relative
continuity of the bit on this subgroup is required.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower IntermediateField InfiniteGalois
open scoped Classical Pointwise
variable {K : Type} [Field K] [CharZero K] {H : Subgroup (Γ K)} {q : H → ZMod 2}

theorem closed_eigen (hH : IsClosed (H:Set (Γ K))) (hc : Continuous q)
    (hq : ∀ x y, q (x*y)=q x+q y) :
    ∃ z : Ω K, z≠0 ∧ ∀ x : H, x.val z=sgnB K (q x)*z := by
  by_cases hh : ∀ x, q x=0
  · exact ⟨1,one_ne_zero,fun x => by rw [hh];simp [sgnB]⟩
  push Not at hh
  obtain ⟨s,hs⟩ := hh
  have h₀ : q 1=0 := by
    have he := hq 1 1
    rw [one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  let φ : H →* Multiplicative (ZMod 2) := {
    toFun := fun x => Multiplicative.ofAdd (q x)
    map_one' := congrArg Multiplicative.ofAdd h₀
    map_mul' := fun x y => congrArg Multiplicative.ofAdd (hq x y) }
  let N := φ.ker.map H.subtype
  have hc' : IsClosed {x : H | q x=0} := isClosed_eq hc continuous_const
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hN : IsClosed (N : Set (Γ K)) :=
    (hc'.isCompact.image continuous_subtype_val).isClosed
  let U : ClosedSubgroup (Γ K) := ⟨N,hN⟩
  have hns : s.val∉(fixedField N).fixingSubgroup := by
    rw [show (fixedField N).fixingSubgroup=N from fixingSubgroup_fixedField U]
    rintro ⟨x,hx,hx'⟩
    have he : x=s := Subtype.ext hx'
    exact hs (he ▸ (show q x=0 from hx))
  rw [IntermediateField.mem_fixingSubgroup_iff] at hns
  push Not at hns
  obtain ⟨z,hz,hne⟩ := hns
  have hfix (x : H) (hx : q x=0) : x.val z=z :=
    (mem_fixedField_iff N _).mp hz _ ⟨x,hx,rfl⟩
  have hsame (x : H) (hx : q x=q s) : x.val z=s.val z := by
    have hsum := hq s⁻¹ s
    rw [inv_mul_cancel,h₀] at hsum
    have he := hfix (s⁻¹*x) (by rw [hq,hx,←hsum])
    change (s.val⁻¹*x.val) z=z at he
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg s.val he
  refine ⟨s.val z-z,sub_ne_zero.mpr hne,?_⟩
  intro x
  rw [map_sub,←AlgEquiv.mul_apply]
  change (x*s).val z-x.val z=_
  have h₁ := (bit_dichotomy _).resolve_left hs
  rcases bit_dichotomy (q x) with ht|ht
  · rw [hsame _ (by rw [hq,ht,zero_add]),hfix _ ht,ht]
    simp [sgnB]
  rw [hfix (x*s) (by rw [hq,ht,h₁];rfl),hsame _ (ht.trans h₁.symm),ht]
  simp [sgnB]

def zsign (b : ZMod 2) : ZI := if b=0 then 1 else -1

theorem zsign_coe (b : ZMod 2) : (zsign b:AA)=sgnB ℚ b := by
  unfold zsign sgnB
  split <;> simp

theorem zsign_detect {k : Type} [Field k] (ρ : ZI →+* k) (h2 : (2:k)≠0)
    {a b : ZMod 2} (he : ρ (zsign a)=ρ (zsign b)) : a=b := by
  rcases bit_dichotomy a with rfl|rfl <;> rcases bit_dichotomy b with rfl|rfl
  · rfl
  · rw [show zsign 0=1 by simp [zsign],show zsign 1= -1 by simp [zsign],map_neg,map_one] at he
    exact (h2 (by linear_combination he)).elim
  · rw [show zsign 0=1 by simp [zsign],show zsign 1= -1 by simp [zsign],map_neg,map_one] at he
    exact (h2 (by linear_combination -he)).elim
  rfl

end ReciprocalSums.RayClassGroups
