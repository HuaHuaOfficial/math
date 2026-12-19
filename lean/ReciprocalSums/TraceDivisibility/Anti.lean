import ReciprocalSums.TraceDivisibility.Roots

/-! Integral use of the already proved vanishing for the twist.
This is only an assertion about *points*: up to a dyadic torsion
correction, each anti-invariant point can be divided by every 2-power. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer AddCommGroup
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
variable {m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}

lemma anti_iff (χ : Quad ℚ) (Q : Geom m) :
    Q ∈ anti m χ ↔ ∀ σ, (twistSystem m χ).ρ σ Q=Q := by
  change (∀ σ, act m σ Q=if χ σ=1 then Q else -Q) ↔
    ∀ σ, System.twistOp (χ σ) (actHom m σ) Q=Q
  apply forall_congr'
  intro σ
  by_cases h : χ σ=1
  · rw [ite_eq_left h,System.twistOp,ite_eq_left h];rfl
  rw [ite_eq_right h,System.twistOp,ite_eq_right h,AddMonoidHom.neg_apply,neg_eq_iff_eq_neg]
  rfl

lemma clear_torsion {M : Type*} [AddCommGroup M] {r n : ℕ} {R T Q : M}
    (hR : (2:ℕ)^n • R=Q) (hr : (2:ℕ)^r • T=0) :
    (2:ℕ)^r • (Q - (2:ℕ)^n • (R-T))=0 := by
  rw [smul_sub _ R T,hR,sub_sub_cancel,smul_comm,hr,smul_zero]

lemma anti_div (s : Sample K ε m)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    (Q : anti m χ) (n : ℕ) :
    ∃ (V : Points (fieldParam χ m)) (r : ℕ),
      (2:ℕ)^r • (Q.val - (2:ℕ)^n • overCut χ m V)=0 := by
  let D := twistSystem m χ
  obtain ⟨g,hg,-⟩ := D.kummer_exists
    (geometric_half s.gates.1.ne' s.gates.2.1.ne) Q.val ((anti_iff χ Q.val).mp Q.property)
  have he : g=0 := Subsingleton.elim _ _
  rw [he] at hg
  obtain ⟨R,f,hR,hf,hz⟩ := hg n
  obtain ⟨T,hT,ht'⟩ := (D.cls_zero f).mp hz
  obtain ⟨r,hr⟩ := mem_primaryComponent.mp hT
  let Z : Geom m := R-T
  have heq : D.diff Z=0 := by
    change D.diff (R-T)=0
    rw [map_sub,ht',hf,sub_self]
  have hv : Z ∈ anti m χ := by
    apply (anti_iff χ Z).mpr
    intro σ
    exact sub_eq_zero.mp (show D.ρ σ Z-(show D.A from Z)=0 from congrFun heq σ)
  have hx : Z ∈ overQuadratic m χ := by
    intro σ hχ
    exact (hv σ).trans (ite_eq_left hχ)
  obtain ⟨V,hV⟩ := (cut_points χ m Z).mp hx
  refine ⟨V,r,?_⟩
  rw [hV]
  exact clear_torsion hR hr

end ReciprocalSums.TraceDivisibility
