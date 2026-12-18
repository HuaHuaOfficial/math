import AstraTarget
import AstraTypeI

/-! Small-element injection for a whole ideal, including zero.
The map on residue pairs is invertible away from its determinant. -/
open Finset AstraBuchstab
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] (e : ZBasis R) {a : Ideal R} {x y : R}

def liftIdeal (a : Ideal R) (x : R) := liftPoint e (companion e a) a x

theorem liftIdeal_spec (ha : a ≠ 0) (hx : x ∈ a) :
    (Ideal.absNorm (companion e a):R)*x = little e a * elem e (liftIdeal e a x) ∧
      decode e (companion e a) a (liftIdeal e a x) = x := by
  obtain ⟨b,hb⟩ : a ∣ gen x := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  obtain ⟨h1,_,h2⟩ := lift_target ha (companion_ne e ha) (little_spec e a ha).1
    (companion_eq e ha) (show gen x = 1*a*b by rwa [one_mul])
  unfold liftIdeal liftPoint decode
  rw [elem_coord]
  exact ⟨h1,h2⟩

theorem liftIdeal_inj (ha : a ≠ 0) : Set.InjOn (liftIdeal e a) (a : Set R) := by
  intro x hx y hy he
  exact (liftIdeal_spec e ha hx).2.symm.trans
    ((congrArg (decode e (companion e a) a) he).trans (liftIdeal_spec e ha hy).2)

theorem Shell.liftIdeal_box [Module.Finite ℤ R] [Module.Free ℤ R] {j X : ℕ}
    (h : Shell j a) (hx : x ∈ a) (hX : height (coord e x) ≤ X) :
    liftIdeal e a x ∈ vBox e j X := by
  simpa only [coord_elem] using h.vbox e hX (liftIdeal_spec e h.ne hx).1

section RowMap
variable {F : Type*} [Field F]

def rowMap (l r z : F × F) : F × F := (dot l z,dot r z)

theorem rowMap_bijective [Finite F] {l r : F × F} (h : det l r ≠ 0) :
    Function.Bijective (rowMap l r) := by
  apply Finite.injective_iff_bijective.mp
  intro u v huv
  have h1 : dot l u = dot l v := congrArg Prod.fst huv
  have h2 : dot r u = dot r v := congrArg Prod.snd huv
  unfold dot at h1 h2
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination r.2 * h1 - l.2 * h2
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination l.1 * h2 - r.1 * h1

end RowMap

variable (p : ℕ)

theorem cast_plane_det (l r : Plane) :
    det (residue p l) (residue p r) = (det l r : ℤ) := by
  simp [det,residue]

theorem cast_plane_nonzero {l r : Plane} (h : ¬ p ∣ (det l r).natAbs) :
    det (residue p l) (residue p r) ≠ 0 := by
  rw [cast_plane_det]
  intro he
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he)
  exact h (by simpa only [Int.natAbs_natCast] using hd)

variable [Fact p.Prime]

def planeEquiv (l r : Plane) (h : ¬ p ∣ (det l r).natAbs) :
    ZMod p × ZMod p ≃ ZMod p × ZMod p :=
  Equiv.ofBijective _ (rowMap_bijective (cast_plane_nonzero p h))

theorem planeEquiv_cast (l r v : Plane) (h : ¬ p ∣ (det l r).natAbs) :
    planeEquiv p l r h (residue p v) = residue p (dot l v,dot r v) := by
  change rowMap (residue p l) (residue p r) (residue p v) = _
  simp [rowMap,dot,residue]

variable [Module.Finite ℤ R] [Module.Free ℤ R]

theorem little_det (ha : a ≠ 0) :
    (det (row e (little e a) 0) (row e (little e a) 1)).natAbs =
      Ideal.absNorm a * Ideal.absNorm (companion e a) := by
  rw [row_norm,little_norm e ha]

theorem exists_liftIdeal_equiv (ha : a ≠ 0)
    (hp : ¬ p ∣ Ideal.absNorm a * Ideal.absNorm (companion e a)) :
    ∃ E : ZMod p × ZMod p ≃ ZMod p × ZMod p,
      ∀ x ∈ a, E (residue p (liftIdeal e a x)) = residue p (coord e x) := by
  let t := Ideal.absNorm (companion e a)
  let u := little e a
  have hu : ¬ p ∣ (det (row e u 0) (row e u 1)).natAbs := by
    rw [little_det e ha]
    exact hp
  have ht : ¬ p ∣ (det ((t:ℤ),0) (0,(t:ℤ))).natAbs := by
    simp only [det,mul_zero,sub_zero,Int.natAbs_mul,Int.natAbs_natCast]
    intro he
    have h : p ∣ t := ((Fact.out : p.Prime).dvd_mul.mp he).elim id id
    exact hp (dvd_mul_of_dvd_right h _)
  let T := planeEquiv p ((t:ℤ),0) (0,(t:ℤ)) ht
  refine ⟨(planeEquiv p (row e u 0) (row e u 1) hu).trans T.symm,?_⟩
  intro x hx
  rw [Equiv.trans_apply,Equiv.symm_apply_eq,planeEquiv_cast]
  unfold T
  rw [planeEquiv_cast]
  have h := congrArg (coord e) (liftIdeal_spec e ha hx).1
  rw [coord_nat,row_product,coord_elem] at h
  apply congrArg (residue p)
  refine h.symm.trans ?_
  ext <;> simp [dot,t,zsmul_eq_mul]

end AstraMean.Lattice
#check AstraMean.Lattice.liftIdeal_inj
#check AstraMean.Lattice.Shell.liftIdeal_box
#check AstraMean.Lattice.planeEquiv_cast
#check AstraMean.Lattice.exists_liftIdeal_equiv
#print axioms AstraMean.Lattice.liftIdeal_inj
#print axioms AstraMean.Lattice.Shell.liftIdeal_box
#print axioms AstraMean.Lattice.planeEquiv_cast
#print axioms AstraMean.Lattice.exists_liftIdeal_equiv
