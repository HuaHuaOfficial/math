import DotsCrossKMark
import DotsCrossMEntry
import DotsSubfieldKummer

/-! Quadratic-field Kummer classes on the actual curve.
The ordinary component dies by its rational torsion bound, then four times
the paired class dies by the two integral projectors.  Restricting after two
extra levels avoids using a rank argument on a particular matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center
open G5.CTSk
open AstraSelmer (Γ Quad)
open scoped Classical DotsCurve.Center.System

variable {χ : Quad ℚ} {τ : Γ ℚ} {α β : ℚ}

theorem cut_pair (D : System) (hs : χ τ ≠ 1) (P : D.A)
    (hp : ∀ σ : cutGroup χ, D.ρ σ.val P = P) :
    ∀ σ, (D.paired χ).ρ σ (P,D.ρ τ P)=(P,D.ρ τ P) := by
  have he (g h : Γ ℚ) (e : χ g = χ h) : D.ρ g P=D.ρ h P := by
    have hh : D.ρ (h⁻¹*g) P=P := hp ⟨h⁻¹*g,by
      change χ (h⁻¹*g)=1
      rw [map_mul,map_inv,e,inv_mul_cancel]⟩
    calc
      D.ρ g P = D.ρ (h*(h⁻¹*g)) P := by rw [mul_inv_cancel_left]
      _ = D.ρ h P := by rw [D.mul,hh]
  intro σ
  change System.pairOp (χ σ) (D.ρ σ) (P,D.ρ τ P) = _
  by_cases h : χ σ = 1
  · rw [System.pairOp,ite_eq_left h]
    exact Prod.ext (hp ⟨σ,h⟩)
      ((D.mul σ τ P).symm.trans (he (σ*τ) τ (by rw [map_mul,h,one_mul])))
  have hm := (Int.units_eq_one_or (χ σ)).resolve_left h
  have ht := (Int.units_eq_one_or (χ τ)).resolve_left hs
  have hστ : χ (σ * τ) = 1 := by rw [map_mul,hm,ht]; simp
  rw [System.pairOp,ite_eq_right h]
  exact Prod.ext ((D.mul σ τ P).symm.trans (hp ⟨σ*τ,hστ⟩)) (he σ τ (hm.trans ht.symm))

theorem ordinary_zero (h : ∀ P : Points α β, IsOfFinAddOrder P)
    {P : Geom α β} {n : ℕ} {x : (diagram α β).Sel}
    (hx : (diagram α β).Level P n x) : x=0 := by
  obtain ⟨R,f,_,hf,rfl⟩ := hx
  apply residual_zero h f
  exact (cl_zero_iff (integral α β f)).mpr ⟨R,fun σ => congrFun hf.symm σ⟩

theorem project_cut (D : System) (hs : χ τ ≠ 1)
    (ht : ∀ z : (D.twist χ).Sel, (2:ℕ) • z=0)
    {Q : (D.paired χ).A} {n : ℕ} {x : (D.paired χ).Sel}
    (hx : (D.paired χ).Level Q (n+2) x)
    (hz : (D.tr χ).onSel x=0) : D.HLevel χ Q.1 n 0 := by
  have hm : extracted D hs (D.shapiro χ x)=0 := by
    change (D.tr χ).onSel ((D.shapiroIso χ hs).symm ((D.shapiroIso χ hs) x))=0
    rw [AddEquiv.symm_apply_apply,hz]
  have hp := trace_paid D ht hs _ hm
  have hL : D.HLevel χ Q.1 n (D.shapiro χ ((2:ℕ)^2 • x)) :=
    (System.Level.lower (n:=n) (k:=2) hx).restrict
  rw [map_nsmul,show (2:ℕ)^2=4 by decide,hp] at hL
  exact hL

theorem cut_zero (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (h : ∀ P : Points α β, IsOfFinAddOrder P)
    (ht : ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0)
    (hs : χ τ ≠ 1) {P : Geom α β}
    (hp : ∀ σ : cutGroup χ, (diagram α β).ρ σ.val P=P) :
    (diagram α β).HKummer χ P 0 := by
  let D := diagram α β
  have halves : ∀ R : (D.paired χ).A, ∃ S, S+S=R := by
    rintro ⟨Y,Z⟩
    obtain ⟨Y',hY⟩ := geometric_half ha hb hab Y
    obtain ⟨Z',hZ⟩ := geometric_half ha hb hab Z
    exact ⟨(Y',Z'),Prod.ext hY hZ⟩
  intro n
  obtain ⟨x,hx⟩ := (D.paired χ).level_exists halves _ (cut_pair D hs P hp) (n+2)
  exact project_cut D hs ht hx (ordinary_zero h (hx.push (D.tr χ)))

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.cut_pair
#print axioms DotsLift.CrossPrime.Triad.ordinary_zero
#print axioms DotsLift.CrossPrime.Triad.project_cut
#print axioms DotsLift.CrossPrime.Triad.cut_zero
