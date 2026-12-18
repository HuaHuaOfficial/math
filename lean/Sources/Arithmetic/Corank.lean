import AstraCyclic
import AstraDyadic

/-!
# Two-adic corank of the full Selmer group

For a discrete two-primary group the dual used to define corank consists
of all additive maps into ℚ₂/ℤ₂.  Compactness of ℤ₂ glues the solutions on
cyclic subgroups to one scalar, giving a single module generator.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve
open scoped Classical

abbrev DualTwo (S : Type*) [AddCommGroup S] := S →+ DyadicModule

section Group
variable {S : Type*} [AddCommGroup S]
    (ht : ∀ x : S, ∃ n : ℕ, (2:ℕ)^n • x=0)
    (hb : ∀ n : ℕ, Finite (layer S n) ∧ Nat.card (layer S n) ≤ 2^n)
include ht hb

theorem dual_two_generator : ∃ f : DualTwo S, ∀ g : DualTwo S, ∃ z : ℤ_[2], z • f=g := by
  obtain ⟨f,hf⟩ := smallest_kernel ht hb DyadicModule
  refine ⟨f,fun g => ?_⟩
  let C (y : S) := {a : ℤ_[2] | g y=a • f y}
  have hc : ∀ y, IsClosed (C y) := fun y => dyadic_closed (f y) (g y)
  have hi (s : Finset S) : (⋂ y ∈ s, C y).Nonempty := by
    obtain ⟨x,hx⟩ := cyclic_on_finite_set ht hb s
    obtain ⟨a,ha⟩ := dyadic_match ht f g (hf g) x
    refine ⟨a,Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => ?_⟩
    obtain ⟨k,hk⟩ := hx y hy
    change g y=a • f y
    rw [←hk,map_zsmul,map_zsmul,ha,smul_comm]
  obtain ⟨z,hz⟩ := CompactSpace.iInter_nonempty hc hi
  refine ⟨z,AddMonoidHom.ext fun y => ?_⟩
  exact (show g y=z • f y from Set.mem_iInter.mp hz y).symm

theorem dual_two_corank :
    Module.Finite ℤ_[2] (DualTwo S) ∧ Module.finrank ℤ_[2] (DualTwo S) ≤ 1 := by
  obtain ⟨f,hf⟩ := dual_two_generator ht hb
  let π := LinearMap.toSpanSingleton ℤ_[2] (DualTwo S) f
  have hs : Function.Surjective π := hf
  exact ⟨Module.Finite.of_surjective π hs,
    (LinearMap.finrank_le_finrank_of_surjective hs).trans_eq (Module.finrank_self ℤ_[2])⟩
end Group

theorem selinf_two_primary {m : ℚ} (x : SelInf m) : ∃ n : ℕ, (2:ℕ)^n • x=0 := by
  obtain ⟨n,hn⟩ := primary_member x.val
  exact ⟨n,Subtype.ext hn⟩

theorem sample_selmer_corank {m : ℚ} {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Module.Finite ℤ_[2] (SelInf m →+ (ℚ_[2] ⧸ lattice)) ∧
    Module.finrank ℤ_[2] (SelInf m →+ (ℚ_[2] ⧸ lattice)) ≤ 1 :=
  dual_two_corank selinf_two_primary (sample_power_control s).2.1

end AstraSelmer
#print axioms AstraSelmer.dual_two_generator
#print axioms AstraSelmer.dual_two_corank
#print axioms AstraSelmer.sample_selmer_corank
