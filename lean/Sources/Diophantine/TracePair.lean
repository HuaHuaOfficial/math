import DotsTraceTransfer
import Mathlib.Algebra.Polynomial.Derivative

/-! Simultaneous preservation of two classes. Evaluation at a simple
branch point is regularized by its derivative times the other factors.
This gives meaningful classes even at two-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace DotsTrace.Pair
open Polynomial
open scoped Classical
variable {F : Type*} [Field F] {p f g b : F[X]} {s d : F}

def atRoot (s d : F) (f : F[X]) : F :=
  (if f.eval s=0 then d*(derivative f).eval s else f.eval s) * f.leadingCoeff

def L (m : F) (f : F[X]) := atRoot 0 m f
def R (m : F) (f : F[X]) := atRoot (-1) (1-m) f

def curve (m : F) : F[X] := X*((X+1)*(X+C m))

lemma at_transfer (hd : d≠0) (hf : f.eval s=0) (hdf : (derivative f).eval s=d)
    (he : f+b^2=p*g) {k : F} (hk : k≠0) (hl : (f+b^2).leadingCoeff=k^2) :
    ∃ z:F, z≠0 ∧ atRoot s d p * atRoot s d g=z^2 := by
  have h₁ : p.eval s * g.eval s = b.eval s^2 := by
    rw [←eval_mul,←he,eval_add,hf,zero_add,eval_pow]
  rw [he,leadingCoeff_mul] at hl
  unfold atRoot
  rw [mul_mul_mul_comm,hl]
  by_cases ht : b.eval s=0
  · have h₂ : (derivative p).eval s*g.eval s + p.eval s*(derivative g).eval s=d := by
      rw [←eval_mul,←eval_mul,←eval_add,←derivative_mul,←he,sq,map_add,derivative_mul]
      simp [ht,hdf]
    rw [ht,zero_pow (by decide)] at h₁
    refine ⟨d*k,mul_ne_zero hd hk,?_⟩
    rw [mul_pow]
    rcases mul_eq_zero.mp h₁ with hp|hg
    · rw [hp,zero_mul,add_zero] at h₂
      have hg : g.eval s≠0 := by intro h;rw [h,mul_zero] at h₂;exact hd h₂.symm
      rw [ite_eq_left hp,ite_eq_right hg,mul_assoc d,h₂]
      ring
    · rw [hg,mul_zero,zero_add] at h₂
      have hp : p.eval s≠0 := by intro h;rw [h,zero_mul] at h₂;exact hd h₂.symm
      rw [ite_eq_right hp,ite_eq_left hg]
      rw [mul_left_comm (p.eval s) d,h₂]
      ring
  have h₀ := mul_ne_zero_iff.mp (h₁.trans_ne (pow_ne_zero 2 ht))
  refine ⟨b.eval s*k,mul_ne_zero ht hk,?_⟩
  simp [h₀.1,h₀.2,h₁,mul_pow]

theorem tag_pair {m : F} (hm : m≠0) (hl : m≠1)
    (he : curve m+b^2=f*g) :
    (∃ z : F,z≠0 ∧ L m f*L m g=z^2) ∧ (∃ z : F,z≠0 ∧ R m f*R m g=z^2) := by
  have h₁ : (X+1:F[X]).leadingCoeff=1 := by simpa only [map_one] using leadingCoeff_X_add_C (1:F)
  have h₂ : (X+C m).leadingCoeff=1 := by simp
  have hp : ((X+1)*(X+C m)).leadingCoeff=(1:F) := by rw [leadingCoeff_mul,h₁,h₂,one_mul]
  have hd : ((X+1)*(X+C m)).natDegree=2 := by
    rw [natDegree_mul (leadingCoeff_ne_zero.mp (h₁.trans_ne one_ne_zero)) (leadingCoeff_ne_zero.mp (h₂.trans_ne one_ne_zero))]
    simp
  obtain ⟨k,hk,hk'⟩ := Square.lc_class hp hd b
  exact ⟨at_transfer hm (by simp [curve]) (by simp [curve,derivative_mul]) he hk hk',
    at_transfer (sub_ne_zero.mpr hl.symm) (by simp [curve])
      (by simp [curve,derivative_mul];ring) he hk hk'⟩

lemma eval_gen {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
    (pb : PowerBasis F E) (t : F) :
    (minpoly F pb.gen).eval t = Algebra.norm F (algebraMap F E t-pb.gen) := by
  rw [Algebra.norm_eq_matrix_det pb.basis,map_sub,AlgHom.commutes,
    ←charpoly_leftMulMatrix pb,Matrix.eval_charpoly]
  rfl

end DotsTrace.Pair
#print axioms DotsTrace.Pair.tag_pair
#print axioms DotsTrace.Pair.eval_gen
