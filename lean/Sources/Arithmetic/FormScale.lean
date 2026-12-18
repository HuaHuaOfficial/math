import AstraProfileScale

/-! Simultaneous scaling and clipping for all linear forms. Outside the
box the whole product remains zero, even when individual factor bounds
are available only on the box. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

def scaleMask (H : ℕ) (s : ℂ) (x : ℤ) := if x.natAbs ≤ H then s else 0

def scaleFamily (H : ℕ) (s : ℂ) (w : Plane → ℤ → ℂ) (p : Plane) := scaled H s (w p)

theorem scaled_as_mask (H : ℕ) (s : ℂ) (f : ℤ → ℂ) (x : ℤ) :
    scaled H s f x = scaleMask H s x * f x := by
  by_cases h : x.natAbs ≤ H <;> simp [scaled,clip,scaleMask,h]

theorem eval_cons_weight (p : Plane) (B : List Plane) (w : Plane → ℤ → ℂ) (v : Plane) :
    evalWeights (p::B) w v = w p (dot p v) * evalWeights B w v := rfl

theorem scaled_eval (H : ℕ) (s : ℂ) (B : List Plane) (w : Plane → ℤ → ℂ) (v : Plane) :
    evalWeights B (scaleFamily H s w) v =
      evalWeights B (fun _ => scaleMask H s) v * evalWeights B w v := by
  induction B with
  | nil => simp [evalWeights]
  | cons p B ih =>
    rw [eval_cons_weight,eval_cons_weight,eval_cons_weight,ih,scaleFamily,scaled_as_mask]
    ring

theorem eval_mask (s : ℂ) (B : List Plane) (v : Plane) {D X : ℕ}
    (hB : ∀ r ∈ B, height r ≤ D) (hv : height v ≤ X) :
    evalWeights B (fun _ => scaleMask (2*D*X) s) v = s^B.length := by
  induction B with
  | nil => simp [evalWeights]
  | cons p B ih =>
    have hp : (dot p v).natAbs ≤ 2*D*X := (dot_size _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hB p (by simp))) hv)
    rw [eval_cons_weight,ih (fun r h => hB r (List.mem_cons_of_mem _ h)),
      List.length_cons,pow_succ',scaleMask,ite_eq_left hp]

variable {R : Type} [CommRing R] (e : ZBasis R)

theorem scaled_form (s : ℂ) (p : Plane) (B : List Plane) (w : Plane → ℤ → ℂ)
    (f : ℤ → ℂ) {D X : ℕ} (hB : ∀ r ∈ p::B, height r ≤ D)
    (hS : ∀ x, formWeight e p B w f x ≠ 0 → height (coord e x) ≤ X) :
    formWeight e p B (scaleFamily (2*D*X) s w) (scaled (2*D*X) s f) =
      fun x => s^(B.length+1) * formWeight e p B w f x := by
  funext x
  rw [formWeight,scaled_eval,scaled_as_mask,mul_mul_mul_comm]
  by_cases hz : formWeight e p B w f x = 0
  · change _ * formWeight e p B w f x = _
    rw [hz,mul_zero,mul_zero]
  · have hv := hS x hz
    have hp : (dot p (coord e x)).natAbs ≤ 2*D*X := (dot_size _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hB p (by simp))) hv)
    rw [eval_mask s B _ (fun r h => hB r (List.mem_cons_of_mem _ h)) hv,
      scaleMask,ite_eq_left hp,pow_succ]
    rfl

end AstraMean.Lattice
#check AstraMean.Lattice.scaled_form
#print axioms AstraMean.Lattice.scaled_eval
#print axioms AstraMean.Lattice.eval_mask
#print axioms AstraMean.Lattice.scaled_form
