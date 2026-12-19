import ReciprocalSums.TraceMatrices.Split
import ReciprocalSums.TraceMatrices.Closed

/-! The four determinant test after a single doubling; valid for orbits of arbitrary length. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

lemma shift_coprime (h : IsCoprime f B) (hc : f ∣ B-P) : IsCoprime f P := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,hc⟩ := hc
  refine ⟨a+b*c,b,?_⟩
  linear_combination ha - b*hc

lemma double_coprime (hd : f ∣ B^2-cubic m) (hb : IsCoprime f (2*B)) (u : k[X]) :
    IsCoprime (f^2) (cubic m) ∧ IsCoprime (f^2) (2*newton m B u) := by
  refine ⟨(shift_coprime hb.of_mul_right_right.pow_right hd).pow_left,?_⟩
  apply IsCoprime.pow_left
  apply shift_coprime hb
  rw [newton, mul_sub,sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd u) 2

variable {L ι : Type} [Field L] [DecidableEq L] (ψ : k →+* L)
  (s : Finset ι) (x y : ι → L)

omit [DecidableEq L] in
lemma double_roots :
    absc (Finset.univ (α:=Fin 2) ×ˢ s) (fun i => x i.2) = absc s x ^ 2 := by
  simp [absc,Finset.prod_product]

omit [DecidableEq L] in
lemma newton_eval (h : ∀ i, y i = (B.map ψ).eval (x i))
    (he : ∀ i, y i ^ 2 = x i * (x i - 1) * (x i - ψ m)) (u : k[X])
    (i : Fin 2 × ι) :
    y i.2 = ((newton m B u).map ψ).eval (x i.2) := by
  simp only [newton,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,cubic_map,
    eval_sub,eval_mul,eval_pow,cubic_eval,←h,he,sub_self,mul_zero,sub_zero]

theorem double_detected (h₀ : m ≠ 0) (h₁ : m ≠ 1)
    (hf : 0 < f.natDegree) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hb : IsCoprime f (2*B)) (hx : f.map ψ = absc s x)
    (hy : ∀ i, y i = (B.map ψ).eval (x i))
    (hp : ∀ i,(E (ψ m)).Nonsingular (x i) (y i))
    (ht : (4:ℕ) • (∑ i ∈ s, Point.some (x i) (y i) (hp i)) ≠ 0)
    {u v : k[X]} (hi : u*(2*B)+v*f=1) :
    Checks m (f.natDegree-1) (f^2) (newton m B u) := by
  obtain ⟨hu,hb'⟩ := double_coprime hd hb u
  have he := fun i => ReciprocalSums.EllipticCurves.equation.mp (hp i).1
  apply detected ψ (Finset.univ (α:=Fin 2) ×ˢ s) (fun i => x i.2) (fun i => y i.2)
    h₀ h₁ (by rw [natDegree_pow];omega) (hf'.pow 2) (newton_div hd hi) hu hb'
    (by rw [Polynomial.map_pow,hx,double_roots]) (newton_eval ψ x y hy he u)
    (fun i => hp i.2)
  rw [Finset.sum_product, Fin.sum_univ_two]
  let z := ∑ i ∈ s, Point.some (x i) (y i) (hp i)
  change (2:ℕ) • (z+z) ≠ 0
  rw [←two_nsmul,smul_smul]
  exact ht

end ReciprocalSums.TraceMatrices
