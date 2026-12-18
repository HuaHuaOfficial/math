import DotsCrossKaiRoot
import KaiMod

/-! Integral change of coordinates for any number of rational lines.
The positive index clears denominators; no monogenicity is required. -/
open scoped Classical NumberField
open AstraMean AstraMean.Lattice AstraBuchstab Finset Filter
open DotsLift.CrossPrime DotsKai
noncomputable section
namespace DotsLift.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {k : ℕ} {F : Forms k} {D : Frame k}
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}

namespace NormPlane
variable (N : NormPlane F e)

def index : ℕ := (det (coord e N.u) (coord e N.v)).natAbs
theorem index_eq : (N.index:ℤ) = det (coord e N.u) (coord e N.v) :=
  Int.natAbs_of_nonneg N.signed.le

theorem index_pos : 0 < N.index := by
  have h : (0:ℤ) < N.index := by rw [N.index_eq]; exact N.signed
  exact_mod_cast h

def left : Plane := ((coord e N.v).2, -(coord e N.v).1)
def right : Plane := (-(coord e N.u).2, (coord e N.u).1)
def rows (i : Fin k) : Plane := F.left i • N.left + F.right i • N.right
def point (x y : ℤ) : 𝓞 E := x • N.u + y • N.v

theorem det_dual : det N.left N.right = (N.index:ℤ) := by
  rw [N.index_eq]
  simp only [left,right,det]
  ring

theorem det_rows (i j : Fin k) :
    det (N.rows i) (N.rows j) =
      (F.left i * F.right j - F.left j * F.right i) * (N.index:ℤ) := by
  rw [← N.det_dual]
  simp only [rows,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,det]
  ring

theorem separate (h : Nondegenerate F) (i j : Fin k) (hij : i ≠ j) :
    det (N.rows i) (N.rows j) ≠ 0 := by
  rw [N.det_rows]
  exact mul_ne_zero (sub_ne_zero.mpr (h.det i j hij)) (by exact_mod_cast N.index_pos.ne')

theorem x_read (x y : ℤ) :
    dot N.left (coord e (N.point x y)) = (N.index:ℤ)*x := by
  rw [N.index_eq]
  simp only [point,left,coord_add,coord_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,dot,det]
  ring

theorem y_read (x y : ℤ) :
    dot N.right (coord e (N.point x y)) = (N.index:ℤ)*y := by
  rw [N.index_eq]
  simp only [point,right,coord_add,coord_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,dot,det]
  ring

theorem read (x y : ℤ) (i : Fin k) :
    dot (N.rows i) (coord e (N.point x y)) = (N.index:ℤ) * V F x y (some i) := by
  rw [V,Int.cast_id,Int.cast_id,mul_add,mul_left_comm,mul_left_comm (N.index:ℤ)
    (F.right i),← N.x_read x y,← N.y_read x y]
  simp only [rows,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,dot]
  ring

theorem decode (α : 𝓞 E) :
    N.point (dot N.left (coord e α)) (dot N.right (coord e α)) =
      (N.index:ℤ) • α := by
  apply coord_injective e
  rw [point,coord_add,coord_smul,coord_smul,coord_smul,N.index_eq]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    left,right,dot,det] <;> ring

theorem realize {α : 𝓞 E} {x y : ℤ}
    (ha : dot N.left (coord e α) = (N.index:ℤ)*x)
    (hb : dot N.right (coord e α) = (N.index:ℤ)*y) : α = N.point x y := by
  have h := N.decode α
  rw [ha,hb,point,mul_smul,mul_smul,← smul_add] at h
  change (N.index:ℤ) • N.point x y = (N.index:ℤ) • α at h
  rw [zsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast] at h
  have hi : (N.index : 𝓞 E) ≠ 0 := by exact_mod_cast N.index_pos.ne'
  exact (mul_left_cancel₀ hi h).symm

theorem norm_point (x y : ℤ) :
    Algebra.norm ℤ (N.point x y) = -(N.charge:ℤ) * V F x y none := N.norm_law x y
theorem ideal_norm (x y : ℤ) :
    Ideal.absNorm (gen (N.point x y)) = N.charge * (V F x y none).natAbs := by
  rw [gen,Ideal.absNorm_span_singleton,N.norm_point,Int.natAbs_mul,
    Int.natAbs_neg,Int.natAbs_natCast]

theorem lattice_coset {α : 𝓞 E} {m : ℕ} {a b : ℤ}
    (h : α - N.point a b ∈ gen (↑(N.index*m):𝓞 E)) :
    ∃ x y : ℤ, α = N.point x y ∧ (m:ℤ) ∣ x-a ∧ (m:ℤ) ∣ y-b := by
  have h1 := cofac_sub e N.left h
  have h2 := cofac_sub e N.right h
  rw [N.x_read,Nat.cast_mul] at h1
  rw [N.y_read,Nat.cast_mul] at h2
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  exact ⟨a+m*u,b+m*v,N.realize (by linear_combination hu) (by linear_combination hv),
    by rw [add_sub_cancel_left]; exact dvd_mul_right _ _,
    by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩

theorem congr_of_point {m : ℕ} {x y a b : ℤ}
    (h : N.point x y - N.point a b ∈ gen (m:𝓞 E))
    (hc : m.Coprime N.index) : (m:ℤ) ∣ x-a ∧ (m:ℤ) ∣ y-b := by
  have h1 := cofac_sub e N.left h
  have h2 := cofac_sub e N.right h
  rw [N.x_read,N.x_read,← mul_sub] at h1
  rw [N.y_read,N.y_read,← mul_sub] at h2
  have hi := (hc.cast : IsCoprime (m:ℤ) (N.index:ℤ))
  exact ⟨hi.dvd_of_dvd_mul_left h1,hi.dvd_of_dvd_mul_left h2⟩

theorem point_congr {m : ℕ} {x y a b : ℤ}
    (hx : (m:ℤ) ∣ x-a) (hy : (m:ℤ) ∣ y-b) :
    N.point x y - N.point a b ∈ gen (m:𝓞 E) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  rw [gen,Ideal.mem_span_singleton]
  refine ⟨N.point r s,?_⟩
  have h1 : (x:𝓞 E)-a = m*r := by exact_mod_cast hr
  have h2 : (y:𝓞 E)-b = m*s := by exact_mod_cast hs
  simp only [point,zsmul_eq_mul]
  linear_combination N.u*h1 + N.v*h2

end NormPlane
#print axioms NormPlane.separate
#print axioms NormPlane.read
#print axioms NormPlane.realize
#print axioms NormPlane.ideal_norm
#print axioms NormPlane.lattice_coset
#print axioms NormPlane.congr_of_point
#print axioms NormPlane.point_congr
end DotsLift.CrossKai
