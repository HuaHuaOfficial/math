import AstraAct
import AstraDetList

/-! The finite Type II geometry, derived from ideal multiplication in any
quadratic ring of integers. Each same-variable line has denominator one. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] (e : ZBasis R)
def directionBound (D : ℕ) := 4*(D+1)*basisBound e
def directionRange (D j : ℕ) := directionBound e D * j
def directionSlack (D : ℕ) := (2*directionBound e D+1)*(8*basisBound e)

theorem directionBound_pos (D : ℕ) : 0 < directionBound e D := by
  have hb := basisBound_pos e
  unfold directionBound
  positivity

variable [IsDedekindDomain R] [Ring.HasFiniteQuotients R] [Infinite R]
  [Module.Finite ℤ R] [Module.Free ℤ R]
  {j D : ℕ} {a : Ideal R} {p : Plane}

theorem Shell.direction_lower (h : Shell j a) (D : ℕ) (hp : p ≠ 0) :
    2 * directionRange e D j + 1 ≤ directionSlack e D * height (direction e p a) := by
  unfold directionRange directionSlack direction
  rw [mul_assoc (2*directionBound e D+1)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (h.act_lower e hp))
  rw [add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add_left h.pos _

omit [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem Shell.direction_upper (h : Shell j a) (hp : height p ≤ D) :
    height (direction e p a) ≤ directionRange e D j :=
  h.act_upper e (hp.trans (Nat.le_succ _))

theorem direction_det (ha : a ≠ 0) {d : Ideal R} (hd : companion e a = d)
    (p r : Plane) :
    (det (direction e p a) (direction e r a)).natAbs =
      ((det p r).natAbs * Ideal.absNorm d)*Ideal.absNorm a := by
  unfold direction
  rw [det_act,Int.natAbs_mul,little_norm e ha,hd]
  ac_rfl

theorem direction_inj_on (U : Finset (Ideal R)) (hu : ∀ a ∈ U, Shell j a)
    {d : Ideal R} (hd : ∀ a ∈ U, companion e a = d) (hp : p ≠ 0) :
    Set.InjOn (direction e p) ↑U := by
  intro a ha b hb he
  exact little_inj e (hu a ha).ne (hu b hb).ne ((hd a ha).trans (hd b hb).symm)
    (act_injective e hp he)

section NumberFields
variable {K : Type} [Field K] [NumberField K]

theorem integral_geometry (hK : Module.finrank ℚ K = 2) (E : ZBasis (𝓞 K))
    (U : Finset (Ideal (𝓞 K))) (hu : ∀ a ∈ U, Shell j a)
    {d : Ideal (𝓞 K)} (hd : ∀ a ∈ U, companion E a = d) (hd0 : d ≠ 0)
    (p : Plane) (B : List Plane) (hp : p ≠ 0)
    (hb : ∀ r ∈ B, det p r ≠ 0) (hD : ∀ r ∈ p::B, height r ≤ D) :
    GP.Geometry (K := K) U (direction E p) (B.map (direction E)) id
      (directionRange E D j) (directionSlack E D) 1 := by
  refine ⟨hK,Function.injective_id.injOn,fun a ha => (norm_pos (hu a ha).ne).ne',
    Nat.one_pos,fun a ha => (hu a ha).direction_lower E D hp,?_,?_⟩
  · intro b h
    change b ∈ (p::B).map (direction E) at h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hr0 : r ≠ 0 := by
      rcases List.mem_cons.mp hr with he|he
      · exact he.symm ▸ hp
      · intro hz
        exact hb r he (by simp [hz,det])
    exact ⟨fun a ha => (hu a ha).direction_upper E (hD r hr),
      direction_inj_on E U hu hd hr0⟩
  · intro b h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    refine ⟨(det p r).natAbs * Ideal.absNorm d,
      Nat.mul_pos (Int.natAbs_pos.mpr (hb r hr)) (norm_pos hd0),?_⟩
    intro a ha
    rw [one_mul]
    exact (direction_det E (hu a ha).ne (hd a ha) p r).symm

end NumberFields
end AstraMean.Lattice
#check AstraMean.Lattice.integral_geometry
#print AstraMean.Lattice.directionRange
#print AstraMean.Lattice.directionSlack
#print axioms AstraMean.Lattice.direction_det
#print axioms AstraMean.Lattice.direction_inj_on
#print axioms AstraMean.Lattice.integral_geometry
