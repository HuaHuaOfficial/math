import DotsAllEmbeddings
import DotsQuadraticTrace

/-! CP127. The actual number field for the restricted cochains is
ℚ(√a) when χ is cut out by a. Compute its degree and identify points
over this field with geometric points fixed by the indicated subgroup. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer IntermediateField WeierstrassCurve
open scoped Classical

abbrev cutGroup (χ : Quad ℚ) := χ.toMonoidHom.ker
abbrev cutField (χ : Quad ℚ) := fixedField (cutGroup χ)
variable (χ : Quad ℚ)

theorem cut_open : IsOpen (cutGroup χ : Set (Γ ℚ)) :=
  (isOpen_discrete ({1} : Set ℤˣ)).preimage χ.continuous

theorem cut_fixing : (cutField χ).fixingSubgroup = cutGroup χ :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨cutGroup χ,(cutGroup χ).isClosed_of_isOpen
    (cut_open χ)⟩

theorem degree_two {s : Γ ℚ} (hs : χ s ≠ 1) :
    Module.finrank ℚ (cutField χ) = 2 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index (Ω ℚ),cut_fixing,
    cutGroup,Subgroup.index_ker]
  let e : Bool → χ.toMonoidHom.range := fun b =>
    if b then ⟨χ s,s,rfl⟩ else ⟨1,1,map_one χ⟩
  have hi : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp [e,Subtype.ext_iff,hs,Ne.symm hs] at h ⊢
  have hu : Function.Surjective e := by
    intro x
    rcases Int.units_eq_one_or x.val with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    exact ⟨true,Subtype.ext (((Int.units_eq_one_or (χ s)).resolve_left hs).trans h.symm)⟩
  rw [←Nat.card_congr (Equiv.ofBijective e ⟨hi,hu⟩),Nat.card_eq_fintype_card]
  rfl

theorem cut_adjoin {a : ℚ} (h : Cuts a χ) {t : Ω ℚ} (ht : t^2 = ι ℚ a) :
    cutField χ = IntermediateField.adjoin ℚ ({t} : Set (Ω ℚ)) := by
  have hn : t ≠ 0 := by
    intro hz
    exact h.ne ((ι ℚ).injective (by rw [←ht,hz,map_zero];simp))
  let L := IntermediateField.adjoin ℚ ({t} : Set (Ω ℚ))
  apply le_antisymm
  · change cutField χ ≤ L
    rw [←InfiniteGalois.fixedField_fixingSubgroup L]
    intro y hy
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    have he : σ t = t := (mem_fixingSubgroup_iff L σ).mp hσ t
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton t))
    rw [h.action ht] at he
    have hc : χ σ = 1 := sign_inj (Ω ℚ) (mul_right_cancel₀ hn
      (he.trans (by rw [sign_one,one_mul])))
    exact (mem_fixedField_iff (cutGroup χ) y).mp hy σ hc
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  apply (mem_fixedField_iff _ _).mpr
  intro σ hσ
  rw [h.action ht,show χ σ=1 from hσ,sign_one,one_mul]

abbrev fieldParam (m : ℚ) := algebraMap ℚ (cutField χ) m

def overCut (m : ℚ) : Points (fieldParam χ m) →+ Geom m :=
  pointHom (cutField χ).val.toRingHom rfl

theorem cut_points (m : ℚ) (P : Geom m) :
    P ∈ overQuadratic m χ ↔ ∃ Q : Points (fieldParam χ m), overCut χ m Q = P := by
  constructor
  · intro hp
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y hx =>
      have he (σ : Γ ℚ) (h : σ ∈ cutGroup χ) : σ x = x ∧ σ y = y := by
        have ht := hp σ h
        rw [act_some,Affine.Point.some.injEq] at ht
        exact ht
      let u : cutField χ := ⟨x,(mem_fixedField_iff _ _).mpr (fun σ h => (he σ h).1)⟩
      let v : cutField χ := ⟨y,(mem_fixedField_iff _ _).mpr (fun σ h => (he σ h).2)⟩
      exact ⟨.some u v ((nonsingular_map (cutField χ).val.toRingHom
        (m:=fieldParam χ m) rfl u v).mp hx),rfl⟩
  rintro ⟨Q,rfl⟩ σ h
  cases Q with
  | zero => rfl
  | some u v hu =>
    have hx : (E (ι ℚ m)).Nonsingular u.val v.val :=
      (nonsingular_map (cutField χ).val.toRingHom (m:=fieldParam χ m) rfl u v).mpr hu
    change act m σ (.some _ _ hx) = .some _ _ hx
    rw [act_some,Affine.Point.some.injEq]
    exact ⟨(mem_fixedField_iff _ _).mp u.property σ h,
      (mem_fixedField_iff _ _).mp v.property σ h⟩

end DotsCurve.Center
#print axioms DotsCurve.Center.degree_two
#print axioms DotsCurve.Center.cut_adjoin
#print axioms DotsCurve.Center.cut_points
