import AstraCTRestriction

/-! The finite-level Selmer comparison is induced by the identity on
point-valued cocycles. It uses E[2] for the coboundary quotient as well. -/
noncomputable section
namespace G5.CTSk
open DotsCurve
open scoped Classical
variable (m : ℚ)

def firstZ : torsionZ (legendre m) 2 ≃+ finiteZ m 1 :=
  restrictEquiv (zEquiv m (global_stable (legendre m))) _ _ (by
    intro f
    exact carry_power (zEquiv m (global_stable (legendre m))) f)

theorem first_zero (z : torsionZ (legendre m) 2) :
    torsionClass (legendre m) 2 z = 0 ↔ finiteClass m 1 (firstZ m z) = 0 := by
  rw [class_zero, finiteClass_zero,pow_one]
  refine exists_congr fun Q => and_congr_right fun _ => ?_
  let g := zEquiv m (global_stable (legendre m))
  change boundary _ Q = z.val ↔ AstraSelmer.boundary m Q = g z.val
  rw [←zEquiv_boundary m (global_stable (legendre m)) Q]
  exact g.injective.eq_iff.symm

def firstMap : torsionH (legendre m) 2 →+ finiteH m 1 :=
  QuotientAddGroup.map _ _ (firstZ m).toAddMonoidHom (by
    intro z hz
    change firstZ m z ∈ finiteB m 1
    exact (QuotientAddGroup.eq_zero_iff (firstZ m z)).mp
      ((first_zero m z).mp ((QuotientAddGroup.eq_zero_iff _).mpr hz)))

theorem firstMap_bijective : Function.Bijective (firstMap m) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := class_surjective _ _ x
    exact (first_zero m z).mpr hx
  intro y
  obtain ⟨z,rfl⟩ := finiteClass_surjective y
  obtain ⟨x,rfl⟩ := (firstZ m).surjective z
  exact ⟨torsionClass _ _ x,rfl⟩

theorem first_compat (x : torsionH (legendre m) 2) :
    classMap m (global_stable (legendre m)) (forgetP (legendre m) 2 x) =
      AstraSelmer.forgetPrimary m (intoPrimary m 1 (firstMap m x)) := by
  obtain ⟨z,rfl⟩ := class_surjective _ _ x
  rfl

def legendre_selmer : sel (legendre m) 2 ≃+ SelStage m 1 :=
  restrictEquiv (AddEquiv.ofBijective _ (firstMap_bijective m)) _ _ (by
    intro x
    change forgetP (legendre m) 2 x ∈ sha (legendre m) ↔
      AstraSelmer.forgetPrimary m (intoPrimary m 1 (firstMap m x)) ∈ AstraSelmer.Sha m
    rw [legendre_sha, first_compat])

end G5.CTSk
#print axioms G5.CTSk.first_zero
#print axioms G5.CTSk.first_compat
#print axioms G5.CTSk.legendre_selmer
