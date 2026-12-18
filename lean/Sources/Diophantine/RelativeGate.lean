import DotsRelativePlaces
import DotsActualFlags

/-! Precisely which norm equations are left. The base here is
a genuine finite intermediate field of the selected algebraic
closure, and the first coefficient is not a square in that field
when a step is nontrivial. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter IntermediateField InfiniteGalois
open scoped Classical Topology

def BinaryNorm {k : Type} [Field k] (a b : k) : Prop :=
  ∃ u v : k, u^2-a*v^2=b

section AnyField
variable {k : Type} [Field k] [CharZero k] {H : Subgroup (Γ k)}
    {q r : Γ k → Scalar} {x y : Ω k}

theorem fixed_finite (ho : IsOpen (H : Set (Γ k))) :
    FiniteDimensional k (fixedField H) := by
  let U : ClosedSubgroup (Γ k) := ⟨H,H.isClosed_of_isOpen ho⟩
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  change IsOpen (fixedField U.toSubgroup).fixingSubgroup.carrier
  rw [InfiniteGalois.fixingSubgroup_fixedField U]
  exact ho

def entry (hx : Eigen H q x) : fixedField H :=
  ⟨x^2,(mem_fixedField_iff _ _).mpr (eigen_square hx)⟩

omit [CharZero k] in
theorem entry_ne (hx : Eigen H q x) : entry hx≠0 :=
  fun h => pow_ne_zero 2 hx.1 (congrArg Subtype.val h)

theorem entry_nonsquare (hx : Eigen H q x) {s : Γ k} (hs : s∈H) (he : q s=1) :
    ¬IsSquare (entry hx) := by
  intro h
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp h
  have hh : x^2=u.val^2 := congrArg Subtype.val hu
  have hf : s u.val=u.val := (mem_fixedField_iff H _).mp u.property _ hs
  have hfx : s x=x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · rw [h,hf]
    rw [h,map_neg,hf]
  have hp := hx.2 s hs
  rw [hfx,he] at hp
  have hu' := mul_right_cancel₀ hx.1 ((one_mul x).trans hp)
  exact zero_ne_one ((sgnB_inj (k:=k)) (show sgnB k 0=sgnB k 1 by simpa [sgnB] using hu'))

omit [CharZero k] in
theorem norm_entry_iff (hx : Eigen H q x) (hy : Eigen H r y) :
    NormPoint H x y ↔ BinaryNorm (entry hx) (entry hy) := by
  constructor
  · rintro ⟨u,v,hu,hv,e⟩
    exact ⟨⟨u,(mem_fixedField_iff _ _).mpr hu⟩,⟨v,(mem_fixedField_iff _ _).mpr hv⟩,Subtype.ext e⟩
  rintro ⟨u,v,e⟩
  exact ⟨u.val,v.val,(mem_fixedField_iff _ _).mp u.property,
    (mem_fixedField_iff _ _).mp v.property,congrArg Subtype.val e⟩

end AnyField

variable {H : Subgroup G} {q r : G → Scalar} {c : Function2}
    {x y : Ω ℚ}

def LocalEquation (hx : Eigen H q x) (hy : Eigen H r y) : Prop :=
  ∀ v a, BinaryNorm (entry (root_at hx v a)) (entry (root_at hy v a))

theorem local_equation_iff (hx : Eigen H q x) (hy : Eigen H r y) :
    LocalNorm H x y ↔ LocalEquation hx hy :=
  ⟨fun h v a => (norm_entry_iff _ _).mp (h v a),
    fun h v a => (norm_entry_iff _ _).mpr (h v a)⟩

def RelativeGate (hq : IsBit H q) (c : Function2) : Prop :=
  ∀ s ∈ H, q s=1 → ∀ b : G → Scalar, Loc b →
    (∀ σ ∈ cut hq, ∀ τ ∈ cut hq, c σ τ=b σ+b τ-b (σ*τ)) →
    let ψ := adjust c (extendSection q s c b) s
    IsBit H ψ → ∀ (x y : Ω ℚ) (hx : Eigen H q x) (hy : Eigen H ψ y),
      FiniteDimensional ℚ (fixedField H) → ¬IsSquare (entry hx) →
      LocalEquation hx hy → BinaryNorm (entry hx) (entry hy)

theorem relative_gate_iff (ho : IsOpen (H : Set G)) (hq : IsBit H q) :
    StepGate hq c ↔ RelativeGate hq c := by
  constructor
  · intro h s hs hq1 b hb he ψ hψ x y hx hy _ _ hL
    have hp := (all_places_norm_iff ho hq hψ hx hy).mpr ((local_equation_iff hx hy).mpr hL)
    exact (norm_entry_iff hx hy).mp ((cup_norm_iff ho hq hψ hx hy).mp (h s hs hq1 b hb he hψ hp))
  intro h s hs hq1 b hb he ψ hψ hL
  obtain ⟨x,hx⟩ := char_eigen ho (q:=q) hq
  obtain ⟨y,hy⟩ := char_eigen ho (q:=ψ) hψ
  have hp := (local_equation_iff hx hy).mp ((all_places_norm_iff ho hq hψ hx hy).mp hL)
  exact (cup_norm_iff ho hq hψ hx hy).mpr ((norm_entry_iff hx hy).mpr
    (h s hs hq1 b hb he hψ x y hx hy (fixed_finite ho) (entry_nonsquare hx hs hq1) hp))

end DotsCurve.Tower
#print axioms DotsCurve.Tower.fixed_finite
#print axioms DotsCurve.Tower.entry_nonsquare
#print axioms DotsCurve.Tower.norm_entry_iff
#print axioms DotsCurve.Tower.relative_gate_iff
