import ReciprocalSums.TraceMatrices.Roots
import ReciprocalSums.TraceMatrices.Class

/-! A single split family over any larger field. No Galois action or choice of roots in k. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {L ι : Type} [Field L] [DecidableEq L] (ψ : k →+* L)
  (s : Finset ι) (x y : ι → L)

omit [DecidableEq L] in
lemma cubic_map : (cubic m).map ψ = cubic (ψ m) := by
  simp [cubic]

omit [DecidableEq L] in
lemma mapped_principal (h₀ : m ≠ 0) (h₁ : m ≠ 1)
    (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hu : IsCoprime f (cubic m))
    (h : ¬Checks m r f B) :
    ∃ a b : (E (ψ m)).CoordinateRing, a≠0 ∧ b≠0 ∧ Ideal.span {a} *
      (hole (ringMap (ψ m) (f.map ψ)) (ringMap (ψ m) (B.map ψ)) (ordinate (ψ m)))^2 =
        Ideal.span {b} := by
  let φ := (ringMap (ψ m)).comp (mapRingHom ψ)
  have hφ : Function.Injective φ := by
    intro f g hfg
    have he : f.map ψ = g.map ψ := ringMap_inj (ψ m) hfg
    ext n
    apply ψ.injective
    rw [←coeff_map, ←coeff_map,he]
  have he : ordinate (ψ m)^2 = φ (cubic m) := by
    change _ = ringMap (ψ m) ((cubic m).map ψ)
    rw [cubic_map,ordinate_sq]
  exact principal_square φ hφ he h₀ h₁ hf hf' hd hu h

theorem detected (h₀ : m ≠ 0) (h₁ : m ≠ 1)
    (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hu : IsCoprime f (cubic m))
    (hb : IsCoprime f (2*B)) (hx : f.map ψ = absc s x)
    (hy : ∀ i, y i = (B.map ψ).eval (x i))
    (hp : ∀ i,(E (ψ m)).Nonsingular (x i) (y i))
    (ht : (2:ℕ) • (∑ i ∈ s, Point.some (x i) (y i) (hp i)) ≠ 0) : Checks m r f B := by
  by_contra h
  obtain ⟨a,b,ha,hb',he'⟩ := mapped_principal ψ h₀ h₁ hf hf' hd hu h
  have h₁' : absc s x ∣ (B.map ψ)^2-cubic (ψ m) := by
    rw [←hx,←cubic_map,←Polynomial.map_pow,←Polynomial.map_sub]
    obtain ⟨d,hdd⟩ := hd
    exact ⟨d.map ψ,by rw [hdd,Polynomial.map_mul]⟩
  have h₂' : IsCoprime (absc s x) (2*B.map ψ) := by
    obtain ⟨u,v,hv⟩ := hb
    refine ⟨u.map ψ,v.map ψ,?_⟩
    have hv' := congrArg (Polynomial.map ψ) hv
    simpa [hx] using hv'
  apply ht
  apply product_class s hp ha hb'
  simp_rw [hy]
  rw [←root_factor x s h₁' h₂',←hx]
  exact he'

end ReciprocalSums.TraceMatrices
