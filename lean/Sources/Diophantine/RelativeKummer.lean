import DotsSingleCup

/-! Elementary Kummer theory for the open subgroups in the flag and
for the corresponding open subgroups at each place.  The fixed field
is described by its actual action in the chosen algebraic closure. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter IntermediateField InfiniteGalois
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k]

def CharOn (H : Subgroup (Γ k)) (q : Γ k → Scalar) : Prop :=
  Loc q ∧ ∀ σ ∈ H, ∀ τ ∈ H, q (σ*τ)=q σ+q τ

def Fixed (H : Subgroup (Γ k)) (x : Ω k) : Prop := ∀ σ ∈ H, σ x=x

def sgnB (k : Type) [Field k] (a : Scalar) : Ω k := if a=0 then 1 else -1

def Eigen (H : Subgroup (Γ k)) (q : Γ k → Scalar) (x : Ω k) : Prop :=
  x≠0 ∧ ∀ σ ∈ H, σ x=sgnB k (q σ)*x

def NormPoint (H : Subgroup (Γ k)) (x y : Ω k) : Prop :=
  ∃ u v : Ω k, Fixed H u ∧ Fixed H v ∧ u^2-x^2*v^2=y^2

variable {H : Subgroup (Γ k)} {q : Γ k → Scalar}

omit [CharZero k] in
theorem CharOn.one (h : CharOn H q) : q 1=0 := by
  have he := h.2 1 H.one_mem 1 H.one_mem
  rw [one_mul] at he
  exact add_left_cancel (show q 1+q 1=q 1+0 by rw [add_zero];exact he.symm)

omit [CharZero k] in
theorem CharOn.inv (h : CharOn H q) {σ} (hσ : σ∈H) : q σ⁻¹= -q σ := by
  apply eq_neg_of_add_eq_zero_right
  rw [←h.2 σ hσ _ (H.inv_mem hσ),mul_inv_cancel,h.one]

omit [CharZero k] in
def cutOver (hq : CharOn H q) : Subgroup (Γ k) where
  carrier := {x | x∈H ∧ q x=0}
  one_mem' := ⟨H.one_mem,hq.one⟩
  mul_mem' := by
    intro x y a b
    exact ⟨H.mul_mem a.1 b.1,by rw [hq.2 _ a.1 _ b.1,a.2,b.2,add_zero]⟩
  inv_mem' := by
    intro x a
    exact ⟨H.inv_mem a.1,by rw [hq.inv a.1,a.2,neg_zero]⟩

omit [CharZero k] in
theorem cutOver_open (ho : IsOpen (H : Set (Γ k))) (hq : CharOn H q) :
    IsOpen (cutOver hq : Set (Γ k)) :=
  ho.inter (IsLocallyConstant.iff_isOpen_fiber.mp ((IsLocallyConstant.iff_eventually_eq _).mpr hq.1) 0)

omit [CharZero k] in
theorem char_coset (hq : CharOn H q) {s : Γ k} (hs : s∈H) (he : q s=1)
    {σ : Γ k} (hσ : σ∈H) (h : q σ=1) : σ*s⁻¹∈cutOver hq :=
  ⟨H.mul_mem hσ (H.inv_mem hs),by
    rw [hq.2 _ hσ _ (H.inv_mem hs),hq.inv hs,h,he,add_neg_cancel]⟩

omit [CharZero k] in
theorem sgnB_sq (a : Scalar) : sgnB k a^2=1 := by
  unfold sgnB
  split <;> simp

omit [CharZero k] in
theorem sgnB_add (a b : Scalar) : sgnB k (a+b)=sgnB k a*sgnB k b := by
  rcases bit_dichotomy a with rfl | rfl <;> rcases bit_dichotomy b with rfl | rfl <;>
    simp [sgnB,show (1:Scalar)+1=0 by rfl]

omit [CharZero k] in
theorem sgnB_map (σ : Γ k) (a : Scalar) : σ (sgnB k a)=sgnB k a := by
  unfold sgnB
  split <;> simp

theorem sgnB_inj : Function.Injective (sgnB k) := by
  intro a b
  rcases bit_dichotomy a with rfl | rfl <;> rcases bit_dichotomy b with rfl | rfl <;>
    simp [sgnB] <;> norm_num

omit [CharZero k] in
theorem eigen_square {x : Ω k} (h : Eigen H q x) : Fixed H (x^2) := by
  intro σ hσ
  rw [map_pow,h.2 σ hσ,mul_pow,sgnB_sq,one_mul]

theorem char_eigen (ho : IsOpen (H : Set (Γ k))) (hq : CharOn H q) :
    ∃ x, Eigen H q x := by
  by_cases he : ∀ σ ∈ H, q σ=0
  · exact ⟨1,one_ne_zero,fun σ hσ => by simp [he σ hσ,sgnB]⟩
  push Not at he
  obtain ⟨s,hs,hn⟩ := he
  have hq1 := (bit_dichotomy _).resolve_left hn
  let L : ClosedSubgroup (Γ k) :=
    ⟨cutOver hq,(cutOver hq).isClosed_of_isOpen (cutOver_open ho hq)⟩
  have hsn : s ∉ (fixedField L.toSubgroup).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField L]
    exact fun e => hn e.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hsn
  push Not at hsn
  obtain ⟨z,hz,hne⟩ := hsn
  have hz' : Fixed (cutOver hq) z := (IntermediateField.mem_fixedField_iff L.toSubgroup z).mp hz
  have eq (σ τ : Γ k) (hσ : σ∈H) (hτ : τ∈H) (h : q σ=q τ) : σ z=τ z := by
    have h0 : τ⁻¹*σ∈cutOver hq :=
      ⟨H.mul_mem (H.inv_mem hτ) hσ,by rw [hq.2 _ (H.inv_mem hτ) _ hσ,hq.inv hτ,h,neg_add_cancel]⟩
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg τ (hz' _ h0)
  refine ⟨s z-z,sub_ne_zero.mpr hne,?_⟩
  intro σ hσ
  rw [map_sub,←AlgEquiv.mul_apply]
  rcases bit_dichotomy (q σ) with h|h
  · rw [eq (σ*s) s (H.mul_mem hσ hs) hs (by rw [hq.2 _ hσ _ hs,h,zero_add]),hz' σ ⟨hσ,h⟩]
    simp [sgnB,h]
  have he' : σ*s∈cutOver hq := ⟨H.mul_mem hσ hs,by rw [hq.2 _ hσ _ hs,h,hq1];rfl⟩
  rw [hz' _ he',eq σ s hσ hs (h.trans hq1.symm)]
  simp [sgnB,h]

end DotsCurve.Tower
#print axioms DotsCurve.Tower.sgnB_inj
#print axioms DotsCurve.Tower.char_eigen
