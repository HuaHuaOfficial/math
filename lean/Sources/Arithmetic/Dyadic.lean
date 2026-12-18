import Mathlib

/-!
# Homomorphisms to the additive quotient of ℚ₂ by ℤ₂

The scalar matching a given pair of values has a closed solution set.
For homomorphisms on a two-primary group, inclusion of kernels implies
pointwise existence of such scalars.
-/
noncomputable section
namespace AstraSelmer

def lattice : Submodule ℤ_[2] ℚ_[2] := (Algebra.linearMap ℤ_[2] ℚ_[2]).range

abbrev DyadicModule := ℚ_[2] ⧸ lattice

theorem mem_lattice (x : ℚ_[2]) : x ∈ lattice ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact a.property
  exact fun hx => ⟨⟨x,hx⟩,rfl⟩

theorem dyadic_rep (x : DyadicModule) : ∃ X : ℚ_[2], lattice.mkQ X=x :=
  Submodule.Quotient.mk_surjective lattice x

theorem dyadic_smul (a : ℤ_[2]) (x : ℚ_[2]) :
    a • lattice.mkQ x = lattice.mkQ ((a : ℚ_[2])*x) := by
  rw [←map_smul,Algebra.smul_def,PadicInt.algebraMap_apply]

theorem dyadic_closed (x y : DyadicModule) :
    IsClosed {a : ℤ_[2] | y=a • x} := by
  obtain ⟨X,rfl⟩ := dyadic_rep x
  obtain ⟨Y,rfl⟩ := dyadic_rep y
  have he : {a : ℤ_[2] | lattice.mkQ Y=a • lattice.mkQ X} =
      {a : ℤ_[2] | ‖Y-(a:ℚ_[2])*X‖ ≤ 1} := by
    ext a
    change lattice.mkQ Y=a • lattice.mkQ X ↔ ‖Y-(a:ℚ_[2])*X‖ ≤ 1
    rw [dyadic_smul,Submodule.mkQ_apply,Submodule.mkQ_apply,
      Submodule.Quotient.eq,mem_lattice]
  rw [he]
  have hc : Continuous (fun a : ℤ_[2] => (a : ℚ_[2])) := continuous_subtype_val
  exact isClosed_le (continuous_const.sub (hc.mul continuous_const)).norm continuous_const

theorem dyadic_ratio (x y : DyadicModule) :
    (∃ a : ℤ_[2], y=a • x) ∨ (∃ a : ℤ_[2], x=(2:ℕ) • (a • y)) := by
  obtain ⟨X,rfl⟩ := dyadic_rep x
  obtain ⟨Y,rfl⟩ := dyadic_rep y
  rcases le_or_gt ‖Y‖ ‖X‖ with h|h
  · left
    by_cases hx : X=0
    · rw [hx,norm_zero] at h
      have hy := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      exact ⟨0,by rw [hy,map_zero,zero_smul]⟩
    have hd : ‖Y/X‖ ≤ 1 := by
      rw [norm_div,div_le_one (norm_pos_iff.mpr hx)]
      exact h
    exact ⟨Padic.lift (Y/X) hd,by rw [dyadic_smul,PadicInt.coe_lift,div_mul_cancel₀ _ hx]⟩
  right
  have hy := (norm_nonneg X).trans_lt h
  have hd : ‖X/Y‖ < 1 := by rw [norm_div,div_lt_one hy]; exact h
  let z : ℤ_[2] := ⟨X/Y,hd.le⟩
  obtain ⟨a,ha⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp hd
  have he : lattice.mkQ X=z • lattice.mkQ Y := by
    rw [dyadic_smul,show (z:ℚ_[2])=X/Y from rfl,div_mul_cancel₀ _ (norm_pos_iff.mp hy)]
  exact ⟨a,by rw [he,ha,mul_smul,Nat.cast_smul_eq_nsmul]⟩

variable {S : Type*} [AddCommGroup S]

theorem dyadic_match (ht : ∀ y : S, ∃ n : ℕ, (2:ℕ)^n • y=0)
    (f g : S →+ DyadicModule) (hker : ∀ y : S, f y=0 → g y=0) (y : S) :
    ∃ a : ℤ_[2], g y=a • f y := by
  rcases dyadic_ratio (f y) (g y) with h | ⟨a,ha⟩
  · exact h
  suffices g y=0 from ⟨0,by rw [this,zero_smul]⟩
  obtain ⟨n,hn⟩ := ht y
  have hg : (2:ℕ)^n • g y=0 := by rw [←map_nsmul,hn,map_zero]
  clear hn
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    apply ih
    rw [←map_nsmul]
    apply hker
    rw [map_nsmul,ha,←mul_smul,←pow_succ,smul_comm,hg,smul_zero]

end AstraSelmer
#print axioms AstraSelmer.dyadic_closed
#print axioms AstraSelmer.dyadic_match
