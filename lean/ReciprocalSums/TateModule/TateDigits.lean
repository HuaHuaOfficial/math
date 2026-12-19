import ReciprocalSums.TateModule.TatePreserve
import ReciprocalSums.SelmerCompanions.JHOne

/-! Finite levels of the geometric representation. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Selmer Filter
open scoped Classical Topology
variable {M : Type*} [AddCommGroup M] (U : Axes M)

theorem rep_equal {x y : ℕ → M} {a b c d : ℤ_[2]}
    (h : Rep U x a b) (g : Rep U y c d) (n : ℕ) (he : x n=y n) :
    digits n a=digits n c ∧ digits n b=digits n d := by
  obtain ⟨i,j,ha,hb,hx⟩ := h n
  obtain ⟨r,s,hc,hd,hy⟩ := g n
  have hh := (coordinates_iff U n).mp (hy.trans (he.symm.trans hx.symm))
  rw [ha,hb,hc,hd,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using hh

abbrev digitMat (n : ℕ) : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod (2^n)) :=
  (digits n).mapMatrix

theorem matrix_equal {f g : M →+ M} {A B : Mat} (h : Describes U f A)
    (k : Describes U g B) (n : ℕ)
    (hp : f (U.P.point n)=g (U.P.point n)) (hq : f (U.Q.point n)=g (U.Q.point n)) :
    digitMat n A=digitMat n B := by
  obtain ⟨h₁,h₂⟩ := rep_equal U h.1 k.1 n hp
  obtain ⟨h₃,h₄⟩ := rep_equal U h.2 k.2 n hq
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)

theorem J_equal (σ τ : Γ ℚ) (n : ℕ)
    (hp : ReciprocalSums.SelmerCompanions.act m (-1) σ ((J_axes h).P.point n) =
          ReciprocalSums.SelmerCompanions.act m (-1) τ ((J_axes h).P.point n))
    (hq : ReciprocalSums.SelmerCompanions.act m (-1) σ ((J_axes h).Q.point n) =
          ReciprocalSums.SelmerCompanions.act m (-1) τ ((J_axes h).Q.point n)) :
    digitMat n (J_matrix h σ) = digitMat n (J_matrix h τ) :=
  matrix_equal (J_axes h) (matrix_spec _ (J_action m) σ)
    (matrix_spec _ (J_action m) τ) n hp hq

theorem J_finite_open (n : ℕ) (σ : Γ ℚ) :
    ∀ᶠ τ : Γ ℚ in 𝓝 σ, digitMat n (J_matrix h τ) = digitMat n (J_matrix h σ) := by
  have hc : Tendsto (fun τ : Γ ℚ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ ℚ => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  have he (P : ReciprocalSums.SelmerCompanions.Geom m (-1)) :
      ∀ᶠ τ : Γ ℚ in 𝓝 σ, ReciprocalSums.SelmerCompanions.act m (-1) τ P=ReciprocalSums.SelmerCompanions.act m (-1) σ P := by
    filter_upwards [hc.eventually (ReciprocalSums.SelmerCompanions.act_stabilizer P)] with τ hτ
    have hh := ReciprocalSums.SelmerCompanions.act_mul σ (σ⁻¹ * τ) P
    rw [mul_inv_cancel_left,hτ] at hh
    exact hh
  filter_upwards [he ((J_axes h).P.point n),he ((J_axes h).Q.point n)] with τ hp hq
  exact J_equal h τ σ n hp hq

end ReciprocalSums.TateModule
