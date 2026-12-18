import AstraCompanion

/-! Exact reparametrization of the two ideal variables.
No choice of narrow class representatives or generators of the unit group
enters. All generators of each target ideal remain in the sum. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open AstraBuchstab
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem gen_dvd {x y : R} : gen x ∣ gen y ↔ x ∣ y := by
  rw [Ideal.dvd_iff_le]
  exact Ideal.span_singleton_le_span_singleton

theorem forward {a b c d : Ideal R} {x u t : R}
    (ha : a ≠ 0) (he : gen u = a*d) (ht : t ∈ d) (hx : gen x = c*a*b) :
    ∃ v : R, t*x = u*v ∧ gen v*d = gen t*c*b := by
  have hd : d ∣ gen t := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have hu : u ∣ t*x := by
    rw [← gen_dvd,gen_mul,he,hx]
    obtain ⟨f,hf⟩ := hd
    exact ⟨f*c*b,by rw [hf]; ac_rfl⟩
  obtain ⟨v,hv⟩ := hu
  refine ⟨v,hv,mul_left_cancel₀ ha ?_⟩
  calc
    _ = (a*d)*gen v := by ac_rfl
    _ = gen (u*v) := by rw [gen_mul,he]
    _ = gen t*(c*a*b) := by rw [← hv,gen_mul,hx]
    _ = _ := by ac_rfl

theorem backward {a b c d : Ideal R} {u v t : R}
    (ht : t ≠ 0) (he : gen u = a*d) (hv : gen v*d = gen t*c*b) :
    ∃ x : R, u*v = t*x ∧ gen x = c*a*b := by
  have h : gen (u*v) = gen t*(c*a*b) := by
    rw [gen_mul,he]
    calc
      _ = a*(gen v*d) := by ac_rfl
      _ = _ := by rw [hv]; ac_rfl
  have hd : t ∣ u*v := gen_dvd.mp ⟨_,h⟩
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,hx,mul_left_cancel₀ (gen_ne ht) ?_⟩
  rw [← gen_mul,← hx,h]

def rhs (d c b : Ideal R) (v : R) : Prop :=
  gen v*d = gen (Ideal.absNorm d:R)*c*b

theorem rhs_unique [CharZero R] [Ring.HasFiniteQuotients R] {b b' c d : Ideal R}
    (hd : d ≠ 0) (hc : c ≠ 0) {v : R} (hb : rhs d c b v) (hb' : rhs d c b' v) :
    b = b' := by
  have ht : (Ideal.absNorm d:R) ≠ 0 := Nat.cast_ne_zero.mpr (norm_pos hd).ne'
  unfold rhs at hb hb'
  exact mul_left_cancel₀ (mul_ne_zero (gen_ne ht) hc) (hb.symm.trans hb')

def up (t u x : R) := rest u (t*x)
def down (t u v : R) := rest t (u*v)

theorem up_down {t u x v : R} (ht : t ≠ 0) (hu : u ≠ 0) (he : t*x = u*v) :
    up t u x = v ∧ down t u v = x := by
  refine ⟨mul_left_cancel₀ hu ?_,mul_left_cancel₀ ht ?_⟩
  · exact (rest_spec (show u ∣ t*x from ⟨v,he⟩)).symm.trans he
  · exact (rest_spec (show t ∣ u*v from ⟨x,he.symm⟩)).symm.trans he.symm

variable [CharZero R] [Ring.HasFiniteQuotients R]

theorem lift_target {a b c d : Ideal R} {u x : R}
    (ha : a ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (he : gen u = a*d)
    (hx : gen x = c*a*b) :
    let v := up (Ideal.absNorm d:R) u x
    (Ideal.absNorm d:R)*x = u*v ∧ rhs d c b v ∧ down (Ideal.absNorm d:R) u v = x := by
  obtain ⟨v,hv,hb⟩ := forward ha he (Ideal.absNorm_mem d) hx
  have ht : (Ideal.absNorm d:R) ≠ 0 := Nat.cast_ne_zero.mpr (norm_pos hd).ne'
  obtain ⟨h1,h2⟩ := up_down ht hu hv
  dsimp only
  rw [h1]
  exact ⟨hv,hb,h2⟩

theorem drop_target {a b c d : Ideal R} {u v : R}
    (hd : d ≠ 0) (hu : u ≠ 0) (he : gen u = a*d)
    (hv : rhs d c b v) :
    let x := down (Ideal.absNorm d:R) u v
    u*v = (Ideal.absNorm d:R)*x ∧ gen x = c*a*b ∧ up (Ideal.absNorm d:R) u x = v := by
  have ht : (Ideal.absNorm d:R) ≠ 0 := Nat.cast_ne_zero.mpr (norm_pos hd).ne'
  obtain ⟨x,hx,hc⟩ := backward ht he (show gen v*d = gen (Ideal.absNorm d:R)*c*b from hv)
  obtain ⟨h1,h2⟩ := up_down ht hu hx.symm
  dsimp only
  rw [h2]
  exact ⟨hx,hc,h1⟩

end AstraMean.Lattice
#check AstraMean.Lattice.lift_target
#check AstraMean.Lattice.drop_target
#print axioms AstraMean.Lattice.rhs_unique
#print axioms AstraMean.Lattice.lift_target
#print axioms AstraMean.Lattice.drop_target
