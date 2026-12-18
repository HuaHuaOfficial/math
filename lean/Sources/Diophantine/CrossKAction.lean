import DotsCrossKSign
import DotsLayerDigits
import AstraShearStep

/-! The integral dyadic Galois action for the unnormalized cubic. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk G5.AstraTate G5.AstraShear WeierstrassCurve DotsCurve.TateImage Filter
open AstraSelmer (Ω Γ ι emb_zero)
open scoped Classical Topology

def rho (α β : ℚ) : Γ ℚ →* G5.AstraShear.End (Geom α β) where
  toFun σ := actHom (stable α β) σ
  map_one' := by
    apply AddMonoidHom.ext
    intro P
    cases P <;> rfl
  map_mul' σ τ := by
    apply AddMonoidHom.ext
    intro P
    exact act_mul (h:=stable α β) σ τ P

variable {α β : ℚ}

@[simp] theorem rho_apply (σ : Γ ℚ) (P : Geom α β) :
    rho α β σ P = act (stable α β) σ P := rfl

theorem rho_fixed (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    FixedTwo (rho α β) :=
  fun σ P hP => geom_fixed_of_two ha hb hab P hP σ

theorem geom_frame (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    Frame (geomTor ha hb hab 1 (-1)) (geomTor ha hb hab (-1) 1) := by
  simp only [geomTor,tor1n,torn1]
  refine ⟨halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab),
    t0_double _ _ _,t1_double _ _ _,Affine.Point.some_ne_zero _,Affine.Point.some_ne_zero _,?_,?_⟩
  · intro h
    rw [T₀,Ta,Affine.Point.some.injEq] at h
    exact emb_zero ha h.1.symm
  intro P hP
  obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) P hP
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp [t01]

variable (U : Axes (Geom α β))

def action : Γ ℚ →* T := matrix U (rho α β)

theorem action_continuous : Continuous (action U) := by
  have hf (n : ℕ) (σ : Γ ℚ) :
      ∀ᶠ τ : Γ ℚ in 𝓝 σ, digitMat n (action U τ)=digitMat n (action U σ) := by
    have hc : Tendsto (fun τ : Γ ℚ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
      have h : Continuous (fun τ : Γ ℚ => σ⁻¹ * τ) := by fun_prop
      simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
    have he (P : Geom α β) : ∀ᶠ τ : Γ ℚ in 𝓝 σ, act (stable α β) τ P=act (stable α β) σ P := by
      filter_upwards [hc.eventually (act_stabilizer (stable α β) P)] with τ hτ
      have hh := act_mul (h:=stable α β) σ (σ⁻¹ * τ) P
      rw [mul_inv_cancel_left,hτ] at hh
      exact hh
    filter_upwards [he (U.P.point n),he (U.Q.point n)] with τ hp hq
    exact matrix_equal U (matrix_spec U (rho α β) τ) (matrix_spec U (rho α β) σ) n hp hq
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro σ
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 ha
  filter_upwards [hf n σ] with τ he
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun A => A i j) he

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.rho_fixed
#print axioms DotsLift.CrossPrime.Triad.geom_frame
#print axioms DotsLift.CrossPrime.Triad.action_continuous
