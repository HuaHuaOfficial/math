import ReciprocalSums.TraceMatrices.Ring

/-! Factorisation of the affine ideal through the full orbit, with arbitrary multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {ι : Type} (x : ι → k) (s : Finset ι)

def absc (s : Finset ι) (x : ι → k) : k[X] :=
  ∏ i ∈ s, (X-C (x i))

lemma root_factor (hd : absc s x ∣ B^2-cubic m)
    (hc : IsCoprime (absc s x) (2*B)) :
    hole (ringMap m (absc s x)) (ringMap m B) (ordinate m) =
      ∏ i ∈ s, pointIdeal m (x i) (B.eval (x i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [absc,Finset.prod_empty,Finset.prod_empty,map_one,Ideal.one_eq_top]
    apply (Ideal.eq_top_iff_one _).mpr
    exact hole_mem_left _ _ _
  | @insert i s hi ih =>
    have h : absc (insert i s) x = (X-C (x i))*absc s x := Finset.prod_insert hi
    rw [h] at hc hd ⊢
    rw [Finset.prod_insert hi,←ih (dvd_of_mul_left_dvd hd) hc.of_mul_left_right,
      map_mul,←point_ideal]
    have hd' := map_dvd (ringMap m) hd
    rw [map_mul,map_sub (ringMap m) (B^2),map_pow,←ordinate_sq] at hd'
    have hc' := hc.map (ringMap m)
    rw [map_mul,map_mul,map_ofNat] at hc'
    exact combine hd' hc'

end ReciprocalSums.TraceMatrices
