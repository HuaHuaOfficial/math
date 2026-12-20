import ReciprocalSums.TraceOrbits.Point

/-! Exact product in the affine ring, pushed to any larger field. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors

lemma hole_rescale {R : Type*} [CommRing R] {a c b y : R} (hc : c ∣ a) (ha : a ∣ c) :
    hole a b y = hole c b y := by
  have sub {a' c' : R} (h : c' ∣ a') : hole a' b y ≤ hole c' b y := by
    obtain ⟨z,rfl⟩ := h
    intro t ht
    obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp ht
    exact Ideal.mem_span_pair.mpr ⟨i*z,j,by ring⟩
  exact le_antisymm (sub hc) (sub ha)

lemma residual_point {R : k[X]} {t b : k} (hl : R.natDegree=1) (ht : R.eval t=0) :
    hole (ringMap m R) (ringMap m (C b)) (ordinate m) = pointIdeal m t b := by
  have hm : R ∣ X-C t := linear_dvd hl ht (by simp)
  have hn : X-C t ∣ R := dvd_iff_isRoot.mpr ht
  rw [hole_rescale (map_dvd (ringMap m) hn) (map_dvd (ringMap m) hm),
    point_ideal,eval_C]

variable {L : Type} [Field L] (ψ : k →+* L)

theorem Residue.mapped [CharZero k] {R u w : k[X]} {t b : k}
    (h : Residue m f B P Q R u w t b) :
    ∃ z : (E (ψ m)).CoordinateRing, z≠0 ∧
      hole (ringMap (ψ m) (f.map ψ)) (ringMap (ψ m) (B.map ψ)) (ordinate (ψ m)) *
      pointIdeal (ψ m) (ψ t) (ψ b) = Ideal.span {z} := by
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
  have hl : (R.map ψ).natDegree=1 := (natDegree_map_eq_of_injective ψ.injective R).trans h.hl
  have ht : (R.map ψ).eval (ψ t)=0 := by rw [eval_map_apply,h.ht,map_zero]
  rw [←residual_point hl ht]
  rw [←Polynomial.map_C]
  apply joined_principal (a:=φ f) (c:=φ R) (B:=φ B) (b:=φ (C b))
    (p:=φ P) (q:=φ Q) (u:=φ u) (w:=φ w) (y:=ordinate (ψ m))
  · simpa only [map_mul,map_sub] using congrArg φ h.hu
  · rw [he]
    simpa only [map_mul,map_sub,map_pow] using congrArg φ h.hw
  · have hv : IsUnit (2*b) := isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero h.hb)
    simpa only [map_mul,map_ofNat] using (hv.map C).map φ
  · simpa only [map_mul,map_sub] using map_dvd φ h.h₀
  · simpa only [map_mul,map_sub,map_add] using map_dvd φ h.h₁
  · rw [he]
    simpa only [map_pow,map_sub] using map_dvd φ h.h₂
  · rw [he]
    simpa only [map_pow,map_mul,map_sub] using congrArg φ h.he
  rw [←map_mul]
  exact (map_ne_zero_iff φ hφ).mpr h.hn

end ReciprocalSums.TraceOrbits
