import ReciprocalSums.GaloisCohomology.CTCochainMap

/-! The split comparison preserves all localization maps and Sha[p] at p=2. -/
noncomputable section
namespace G5.CTSk
open ReciprocalSums.EllipticCurves
open scoped Classical
variable (m : ℚ) (k : Type) [Field k] [CharZero k]

theorem legendre_specialize (Q : Geometric (legendre m)) :
    specialize (legendre m) k Q = ReciprocalSums.Selmer.mapGeom (Rat.castHom k) m Q := by
  cases Q <;> rfl

theorem legendre_restrict (x : HOne (global_stable (legendre m))) :
    classMap ((Rat.castHom k) m) (local_stable (legendre m) k)
        (restrictH (legendre m) k x) =
      ReciprocalSums.Selmer.resH (Rat.castHom k) m
        (classMap m (global_stable (legendre m)) x) := by
  obtain ⟨z,rfl⟩ := cl_surjective x
  change ReciprocalSums.Selmer.cl _ (zEquiv _ _ (restrictZ (legendre m) k z)) =
    ReciprocalSums.Selmer.cl _ (ReciprocalSums.Selmer.resZ (Rat.castHom k) m (zEquiv _ _ z))
  apply congrArg
  apply Subtype.ext
  funext σ
  exact legendre_specialize m k _

theorem local_zero_iff (x : HOne (global_stable (legendre m))) :
    restrictH (legendre m) k x = 0 ↔
    ReciprocalSums.Selmer.resH (Rat.castHom k) m (classMap m (global_stable (legendre m)) x) = 0 := by
  rw [← legendre_restrict]
  exact (map_eq_zero_iff (classMap ((Rat.castHom k) m) (local_stable (legendre m) k))
    (classMap_bijective ((Rat.castHom k) m) (local_stable (legendre m) k)).1).symm

theorem legendre_sha (x : HOne (global_stable (legendre m))) :
    x ∈ sha (legendre m) ↔ classMap m (global_stable (legendre m)) x ∈ ReciprocalSums.Selmer.Sha m :=
  and_congr (local_zero_iff m ℝ x)
    (forall_congr' fun q => forall_congr' fun _ => local_zero_iff m ℚ_[q] x)

def restrictEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A : AddSubgroup G) (B : AddSubgroup H)
    (he : ∀ x, x ∈ A ↔ e x ∈ B) : A ≃+ B where
  toFun x := ⟨e x.val, (he _).mp x.property⟩
  invFun y := ⟨e.symm y.val, (he _).mpr (by rw [e.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem carry_two {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (x : G) :
    (2:ℕ) • x = 0 ↔ e x + e x = 0 := by
  rw [two_smul, ← map_add]
  exact (map_eq_zero_iff e e.injective).symm

theorem carry_power {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (x : G) :
    (2:ℕ) • x = 0 ↔ (2:ℕ)^1 • e x = 0 := by
  rw [pow_one, ← map_nsmul]
  exact (map_eq_zero_iff e e.injective).symm

def legendre_sha_two : shaP (legendre m) 2 ≃+ ReciprocalSums.Selmer.ShaTwo m :=
  restrictEquiv (classEquiv m (global_stable (legendre m))) _ _ (by
    intro x
    refine and_congr (legendre_sha m x) ?_
    exact carry_two (classEquiv m (global_stable (legendre m))) x)

end G5.CTSk
