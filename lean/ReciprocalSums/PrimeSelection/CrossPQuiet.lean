import ReciprocalSums.PrimeSelection.CrossPGovern
import Mathlib.GroupTheory.PGroup

/-! The unknown twisted four-lift need not factor through the old
extension. On a fixed subgroup its mixed cup nevertheless vanishes. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {a c : Mark} {h : G → Scalar}

/-- Only exponent four and compactness enter the index calculation. -/
def Quiet (H : Subgroup G) (P : G → Prop) : Prop :=
  ∃ U : Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃ k:ℕ, U.index=2^k) ∧
    ∀g∈U, P g.val

theorem code_square (a : Mark) (g : G) : code a (g^2)=0 := by
  rw [sq,code_mul]
  exact Prod.ext (twice _) (twice _)

private theorem build (a c : Mark) (h : G → Scalar)
    (hl : Loc h) (hone : h 1=0)
    (hm : ∀ g j:G, code c g=0 → h (g*j)=h g+h j)
    (hc : ∀ g j:G, code a g=0 → code c g=0 → h (j*g*j⁻¹)=h g)
    {H : Subgroup G} (hH : IsClosed (H:Set G)) :
    Quiet H (fun g => code a g=0 ∧ code c g=0 ∧ h g=0) := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let U : Subgroup H := {
    carrier := {g | code a g.val=0 ∧ code c g.val=0 ∧ h g.val=0}
    one_mem' := ⟨code_one a,code_one c,hone⟩
    mul_mem' := by
      rintro g j ⟨ga,gc,gh⟩ ⟨ja,jc,jh⟩
      exact ⟨(code_mul a g.val j.val).trans (by rw [ga,ja,zero_add]),
        (code_mul c g.val j.val).trans (by rw [gc,jc,zero_add]),
        (hm g.val j.val gc).trans (by rw [gh,jh,zero_add])⟩
    inv_mem' := by
      rintro g ⟨ga,gc,gh⟩
      have e := hm g.val g.val⁻¹ gc
      rw [mul_inv_cancel,hone,gh,zero_add] at e
      exact ⟨(code_inv a g.val).trans (by rw [ga,neg_zero]),
        (code_inv c g.val).trans (by rw [gc,neg_zero]),e.symm⟩ }
  have hu : IsOpen (U:Set H) := by
    apply U.isOpen_of_mem_nhds (g:=1)
    have h₁ : Loc (fun g:H => code a g.val) := (code_loc a).pre continuous_subtype_val
    have h₂ : Loc (fun g:H => code c g.val) := (code_loc c).pre continuous_subtype_val
    have h₃ : Loc (fun g:H => h g.val) := hl.pre continuous_subtype_val
    filter_upwards [h₁ 1,h₂ 1,h₃ 1] with g x y z
    exact ⟨x.trans (code_one a),y.trans (code_one c),z.trans hone⟩
  have hn : U.Normal := by
    constructor
    rintro g ⟨ga,gc,gh⟩ j
    exact ⟨(central_code a j.val g.val).trans ga,(central_code c j.val g.val).trans gc,
      (hc g.val j.val ga gc).trans gh⟩
  refine ⟨U,hu,hn,?_,fun g hg => hg⟩
  letI : Finite (H ⧸ U) := U.quotient_finite_of_isOpen hu
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  refine QuotientGroup.induction_on y (fun x => ⟨2,?_⟩)
  rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  have e : (x^((2:ℕ)^2)).val = (x.val^2)^2 := by
    change x.val^((2:ℕ)^2) = _
    rw [←pow_mul] <;> rfl
  change code a (x^((2:ℕ)^2)).val=0 ∧ code c (x^((2:ℕ)^2)).val=0 ∧ h (x^((2:ℕ)^2)).val=0
  rw [e,code_square,code_square]
  refine ⟨rfl,rfl,?_⟩
  rw [sq (x.val^2),hm _ _ (code_square c _),twice]

theorem Governs.quiet (hh : Governs a c h) {H : Subgroup G} (hH : IsClosed (H:Set G)) :
    Quiet H (fun g => code a g=0 ∧ code c g=0 ∧ h g=0) :=
  build a c h hh.lc hh.one
    (fun g j hg => by rw [hh.prod,plane,hg];simp [br])
    (fun _ j ha hc => hh.conj ha hc j) hH

theorem quiet_plane (a c : Mark) {H : Subgroup G} (hH : IsClosed (H:Set G)) :
    ∃ U : Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃ k:ℕ, U.index=2^k) ∧
      ∀g∈U,∀j∈U,plane a c g.val j.val=0 := by
  obtain ⟨U,ho,hn,hk,hv⟩ := build a c (fun _ => 0) (fun _ => Eventually.of_forall
    (fun _ => rfl)) rfl (by simp) (by simp) hH
  refine ⟨U,ho,hn,hk,fun g hg j hj => ?_⟩
  rw [plane,(hv g hg).2.1,(hv j hj).1]
  simp [br]

end ReciprocalSums.CrossPrime.Govern
