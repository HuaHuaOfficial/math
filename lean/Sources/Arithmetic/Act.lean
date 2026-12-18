import AstraLatticeBox

/-! Every nonzero linear form gives an injective direction on each
complementary ideal class. A uniform lower bound follows by pairing it
with one of the coordinate forms. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

def mate (p : Plane) : Plane := if p.1 = 0 then (1,0) else (0,1)

theorem mate_height (p : Plane) : height (mate p) = 1 := by
  unfold mate
  split <;> simp [height]

theorem det_mate {p : Plane} (hp : p ≠ 0) : det p (mate p) ≠ 0 := by
  unfold mate
  split
  next h =>
    have h2 : p.2 ≠ 0 := fun he => hp (Prod.ext h he)
    simp [det,h2]
  next h => simp [det,h]

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem act_ne_zero {x : R} (hx : x ≠ 0) {p : Plane} (hp : p ≠ 0) :
    act e x p ≠ 0 := by
  have hn : 0 < (Algebra.norm ℤ x).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact norm_pos (gen_ne hx)
  have h := det_act e x p (mate p)
  intro he
  rw [he] at h
  have hz : det p (mate p) * Algebra.norm ℤ x = 0 := by
    rw [← h]
    simp [det]
  exact mul_ne_zero (det_mate hp) (by omega) hz

theorem act_injective {p : Plane} (hp : p ≠ 0) :
    Function.Injective (fun x => act e x p) := by
  intro x y he
  have hs : act e (x-y) p = act e x p - act e y p := by
    ext <;> simp only [act,sub_mul,coord_sub,dot,Prod.fst_sub,Prod.snd_sub] <;> ring
  by_contra h
  exact act_ne_zero e (sub_ne_zero.mpr h) hp (hs.trans (sub_eq_zero.mpr he))

variable [Infinite R] {j : ℕ} {a : Ideal R}

theorem Shell.act_lower (h : Shell j a) {p : Plane} (hp : p ≠ 0) :
    j ≤ 8*basisBound e * height (act e (little e a) p) := by
  let u := little e a
  have hv : height (act e u (mate p)) ≤ 4*basisBound e*j := by
    refine (act_bound e u (mate p)).trans ?_
    rw [mate_height]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.upper e))).trans_eq (by ring)
  have hd : j^2 ≤ (det (act e u p) (act e u (mate p))).natAbs := by
    rw [det_act,Int.natAbs_mul]
    exact (h.lower e).trans (Nat.le_mul_of_pos_left _
      (Int.natAbs_pos.mpr (det_mate hp)))
  have he := hd.trans ((det_size _ _).trans (Nat.mul_le_mul_left _ hv))
  apply Nat.le_of_mul_le_mul_left _ h.pos
  rw [← sq]
  exact he.trans_eq (by unfold u; ring)

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem Shell.act_upper (h : Shell j a) {p : Plane} {D : ℕ} (hp : height p ≤ D) :
    height (act e (little e a) p) ≤ (4*D*basisBound e)*j := by
  refine (act_bound e _ _).trans ?_
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
    (Nat.mul_le_mul_left _ (h.upper e))).trans_eq (by ring)

omit [Infinite R] in
theorem act_right_injective {x : R} (hx : x ≠ 0) : Function.Injective (act e x) := by
  intro p q he
  have hs : act e x (p-q) = act e x p - act e x q := by
    ext <;> simp only [act,dot,Prod.fst_sub,Prod.snd_sub] <;> ring
  by_contra h
  exact act_ne_zero e hx (sub_ne_zero.mpr h) (hs.trans (sub_eq_zero.mpr he))

def direction (p : Plane) (a : Ideal R) := act e (little e a) p

theorem direction_injective : Function.Injective (direction e) := by
  intro p q he
  have h : (1:Ideal R) ≠ 0 := one_ne_zero
  exact act_right_injective e (little_spec e 1 h).1 (congrFun he 1)

end AstraMean.Lattice
#check AstraMean.Lattice.Shell.act_lower
#check AstraMean.Lattice.Shell.act_upper
#print axioms AstraMean.Lattice.act_injective
#print axioms AstraMean.Lattice.Shell.act_lower
#print axioms AstraMean.Lattice.direction_injective
