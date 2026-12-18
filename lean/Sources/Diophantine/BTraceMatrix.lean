import DotsBTraceBasis

/-! Four explicit determinants, each of order r+1, all sharing rows 1..r. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsBTrace
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open Matrix
def minor (r : ℕ) (f B : k[X]) (L : Fin (r+1) → k) : Matrix (Fin (r+1)) (Fin (r+1)) k :=
  Matrix.of fun i j => Fin.cases (L j)
    (fun i' => (basis f B j.val).coeff (r+2+i'.val)) i

def topRow (r : ℕ) : Fin (r+1) → k := fun j => if j = Fin.last r then 1 else 0

def evalRow (r : ℕ) (f B : k[X]) (x : k) : Fin (r+1) → k :=
  fun j => (basis f B j.val).eval x

lemma trim_rows (f B : k[X]) (L v : Fin (r+1) → k) (i : Fin r) :
    ((minor r f B L) *ᵥ v) i.succ = (transfer f B v).coeff (r+2+i.val) := by
  simp only [mulVec, dotProduct, minor,of_apply,Fin.cases_succ,
    transfer,finsetSum_coeff,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma top_first (f B : k[X]) (v : Fin (r+1) → k) :
    ((minor r f B (topRow r)) *ᵥ v) 0 = v (Fin.last r) := by
  simp [mulVec, dotProduct, minor, topRow]

lemma eval_first (f B : k[X]) (v : Fin (r+1) → k) (x : k) :
    ((minor r f B (evalRow r f B x)) *ᵥ v) 0 = (transfer f B v).eval x := by
  simp only [mulVec, dotProduct, minor, of_apply,Fin.cases_zero,
    transfer,eval_finsetSum,eval_mul,eval_C,evalRow]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def test (r : ℕ) (f B : k[X]) (x : k) : k :=
  (minor r f B (evalRow r f B x)).det

def upper (r : ℕ) (f B : k[X]) : k :=
  (minor r f B (topRow r)).det

lemma choose_top (hu : upper r f B ≠ 0) :
    ∃ v : Fin (r+1) → k, v (Fin.last r) = 1 ∧
      ∀ i : Fin r, (transfer f B v).coeff (r+2+i.val) = 0 := by
  have hs : Function.Surjective (minor r f B (topRow r)).mulVec :=
    mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu))
  obtain ⟨v,hv⟩ := hs (Pi.single 0 1)
  refine ⟨v,?_,?_⟩
  · rw [←top_first f B v,hv,Pi.single_eq_same]
  intro i
  rw [←trim_rows f B (topRow r) v i,hv]
  simp

lemma avoid {x : k} (h : test r f B x ≠ 0) {v : Fin (r+1) → k} (ht : v (Fin.last r) = 1)
    (hv : ∀ i : Fin r, (transfer f B v).coeff (r+2+i.val) = 0) :
    (transfer f B v).eval x ≠ 0 := by
  intro he
  have hz : minor r f B (evalRow r f B x) *ᵥ v = 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (eval_first _ _ _ _).trans he
    · exact (trim_rows _ _ _ _ _).trans (hv i)
  have heq : v=0 :=
    mulVec_injective_of_det_ne_zero (M:=minor r f B (evalRow r f B x)) h
      (hz.trans (mulVec_zero _).symm)
  simp [heq] at ht

end DotsBTrace
#print axioms DotsBTrace.choose_top
#print axioms DotsBTrace.avoid
