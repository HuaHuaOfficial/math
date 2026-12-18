import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/-! One ambient thick layer. The finite image need not be isotropic.
Only its mixed cup with *the whole normalized singular translation orbit*
and the clock-balance relation are used. -/
noncomputable section
open Module
namespace DotsCT.Weave
set_option maxHeartbeats 1200000
variable {F : Type} [CommRing F] [IsDomain F] [IsPrincipalIdealRing F]
variable {R P : Type} [AddCommGroup R] [Module F R] [Module.Finite F R]
  [AddCommGroup P] [Module F P] [Module.Finite F P]

omit [IsPrincipalIdealRing F] [Module.Finite F P] in
theorem count_range (f : R →ₗ[F] P) :
    finrank F (LinearMap.range f) + finrank F (LinearMap.ker f) = finrank F R := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.ker f).finrank_quotient_add_finrank

private theorem count_map (y : R →ₗ[F] P) (I : Submodule F R) :
    finrank F (I.map y) + finrank F (I ⊓ LinearMap.ker y : Submodule F R) = finrank F I := by
  have h := count_range (y.comp I.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
  have e := (Submodule.equivSubtypeMap I ((LinearMap.ker y).comap I.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rwa [e] at h

/-- Loss of orbit rank between two nested clock images cannot exceed their codimension. -/
theorem clock_loss (y : R →ₗ[F] P) {I J : Submodule F R} (hij : I ≤ J) :
    finrank F (J.map y) + finrank F I ≤ finrank F (I.map y) + finrank F J := by
  have hi := count_map y I
  have hj := count_map y J
  have h := Submodule.finrank_mono
    (show I ⊓ LinearMap.ker y ≤ J ⊓ LinearMap.ker y from inf_le_inf hij le_rfl)
  omega

/-- No splitting or saturation of either submodule is assumed. The range of evaluation
is finite torsion-free over the PID, so its dual has the same rank. -/
theorem perpendicular (B : P →ₗ[F] Module.Dual F P) (hb : Function.Injective B)
    (U G : Submodule F P) (h : ∀ x ∈ U, ∀ z ∈ G, B z x = 0) :
    finrank F U + finrank F G ≤ finrank F P := by
  let L : P →ₗ[F] Module.Dual F G := (B.comp G.subtype).flip
  let S : G →ₗ[F] Module.Dual F (LinearMap.range L) := (LinearMap.range L).subtype.flip
  have hi : Function.Injective S := by
    intro z w e
    apply Subtype.ext
    apply hb
    ext x
    exact DFunLike.congr_fun e (L.rangeRestrict x)
  have hker : U ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext z
    exact h x hx _ z.property
  let hfin : Module.Finite F (LinearMap.range L) :=
    Module.Finite.of_surjective L.rangeRestrict L.surjective_rangeRestrict
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=F) (M:=LinearMap.range L)
  let : Module.Finite F (Module.Dual F (LinearMap.range L)) := Module.Finite.of_basis b.dualBasis
  have hd : finrank F (Module.Dual F (LinearMap.range L)) = finrank F (LinearMap.range L) := by
    rw [Module.finrank_eq_card_basis b.dualBasis, Module.finrank_eq_card_basis b]
  have hG := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd] at hG
  have hU := Submodule.finrank_mono hker
  have hL := count_range L
  omega

/-- At a fresh inert prime, the translated singular data bound the entire *old* finite
image. The direction of orthogonality is fixed; no symmetry of B is needed. -/
theorem mixed_rank {k D r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) (hD : 0 < D)
    (t : Module.End F R) (T : Module.End F P)
    (hdim : finrank F P = 2 * (k * D))
    (ht : ∀ i ≤ k, finrank F (LinearMap.range (t ^ (k - i))) = i * D)
    (hT : 2 * ((k - r) * D) ≤ finrank F (LinearMap.range (T ^ r)))
    (hnil : T ^ k = 0)
    (B : P →ₗ[F] Module.Dual F P) (hb : Function.Injective B)
    (hbal : ∀ z x : P, B ((T ^ r) z) x = B z ((T ^ r) x))
    (U : Submodule F P) (hkill : ∀ x ∈ U, (T ^ r) x = 0)
    (y : R →ₗ[F] P)
    (hy : ∀ a : R, (T ^ (k-r)) (y a) = y ((t ^ (k-r)) a))
    (hcup : ∀ x ∈ U, ∀ a : R, B (y a) x = 0)
    (hfresh : r * D ≤ finrank F (LinearMap.range (y.comp (t ^ (k-s))))) :
    r ≤ s ∧ finrank F U ≤ s * D := by
  rw [LinearMap.range_comp] at hfresh
  have hrs : r ≤ s := by
    have z := hfresh.trans (Submodule.finrank_map_le y _)
    rw [ht _ hs] at z
    exact Nat.le_of_mul_le_mul_right z hD
  refine ⟨hrs, ?_⟩
  have hij : LinearMap.range (t ^ (k-r)) ≤ LinearMap.range (t ^ (k-s)) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨(t ^ (s-r)) a, ?_⟩
    rw [show k-r = k-s + (s-r) by omega, pow_add, mul_apply_eq_comp]
  have hloss := clock_loss y hij
  rw [ht _ hr, ht _ hs] at hloss
  let G := LinearMap.range (T ^ r) ⊔ LinearMap.range y
  have hperp : finrank F U + finrank F G ≤ finrank F P := by
    apply perpendicular B hb U G
    intro x hx z hz
    obtain ⟨z₁, ⟨w,rfl⟩, z₂, ⟨a,rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, LinearMap.add_apply, hbal, hkill x hx, map_zero, hcup x hx, add_zero]
  have hker : LinearMap.range (T ^ r) ≤ G ⊓ LinearMap.ker (T ^ (k-r)) := by
    refine le_inf le_sup_left ?_
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hr, hnil]
    rfl
  have him : (LinearMap.range (t ^ (k-r))).map y ≤ G.map (T ^ (k-r)) := by
    rintro _ ⟨_, ⟨a,rfl⟩, rfl⟩
    exact ⟨y a, (show LinearMap.range y ≤ G from le_sup_right) ⟨a,rfl⟩, hy a⟩
  have h₁ := Submodule.finrank_mono hker
  have h₂ := Submodule.finrank_mono him
  have h₃ := count_map (T ^ (k-r)) G
  rw [Nat.sub_mul] at hT
  have h₄ := Nat.mul_le_mul_right D hr
  omega

variable {A C : Type} [AddCommGroup A] [Module F A] [Module.Finite F A]
    [AddCommGroup C] [Module F C] [Module.Finite F C]

/-- The common kernel carries, and the fresh orbit restores the rD directions.
Both maps are at the same thick level. No assumption of equality of local images. -/
theorem move_width {k D r s : ℕ} (hr : r ≤ k) (hs : s ≤ k)
    (old : A →ₗ[F] P) (fresh : C →ₗ[F] P)
    (hstart : (2*k-r)*D < finrank F A)
    (hgain : r*D < finrank F (LinearMap.range old))
    (hcap : finrank F (LinearMap.range old) ≤ s*D)
    (keep : LinearMap.ker old →ₗ[F] LinearMap.ker fresh) (hkeep : Function.Injective keep)
    (hread : r*D ≤ finrank F (LinearMap.range fresh)) :
    r < s ∧ (2*k-s)*D < finrank F C := by
  have hadv : r < s := by
    by_contra! h
    exact hgain.not_ge (hcap.trans (Nat.mul_le_mul_right D h))
  refine ⟨hadv, ?_⟩
  have h₁ := count_range old
  have h₂ := count_range fresh
  have h₃ := LinearMap.finrank_le_finrank_of_injective hkeep
  have h₄ := Nat.mul_le_mul_right D hr
  have h₅ := Nat.mul_le_mul_right D hs
  rw [Nat.sub_mul, Nat.mul_assoc] at hstart ⊢
  omega

end DotsCT.Weave
#print axioms DotsCT.Weave.count_range
#print axioms DotsCT.Weave.perpendicular
#print axioms DotsCT.Weave.clock_loss
#print axioms DotsCT.Weave.mixed_rank
#print axioms DotsCT.Weave.move_width
