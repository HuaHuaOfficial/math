import ReciprocalSums.Arithmetic.HOne
import ReciprocalSums.Diophantine.ThirdDirection
import ReciprocalSums.Diophantine.LayerDigits

/-! A continuous integral Galois representation on the
chosen Legendre torsion tower; its three directions are genuine. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer Filter
open scoped Classical Topology
variable {K : ℕ} {ε m : ℚ} (U : Axes (Geom m))

def action : Γ ℚ →* T := matrix U (rho m)

theorem action_continuous : Continuous (action U) := by
  have hf (n : ℕ) (σ : Γ ℚ) :
      ∀ᶠ τ : Γ ℚ in 𝓝 σ, digitMat n (action U τ)=digitMat n (action U σ) := by
    have hc : Tendsto (fun τ : Γ ℚ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
      have h : Continuous (fun τ : Γ ℚ => σ⁻¹ * τ) := by fun_prop
      simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
    have he (P : Geom m) : ∀ᶠ τ : Γ ℚ in 𝓝 σ, act m τ P=act m σ P := by
      filter_upwards [hc.eventually (act_stabilizer P)] with τ hτ
      have hh := act_mul σ (σ⁻¹ * τ) P
      rw [mul_inv_cancel_left,hτ] at hh
      exact hh
    filter_upwards [he (U.P.point n),he (U.Q.point n)] with τ hp hq
    exact matrix_equal U (matrix_spec U (rho m) τ) (matrix_spec U (rho m) σ) n hp hq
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

theorem action_mod_four (h : Sample K ε m) (hd : Three U) : ModFour (action U) := by
  have hp : U.P.point 2+U.P.point 2 = U.P.point 1 := U.P.step 1
  have hq : U.Q.point 2+U.Q.point 2 = U.Q.point 1 := U.Q.step 1
  obtain ⟨⟨δ,dP,dQ⟩,⟨σ,sP,sQ⟩,⟨τ,tP,tQ⟩⟩ := hd
  refine ⟨?_,⟨δ,?_⟩,⟨σ,?_⟩,⟨τ,?_⟩⟩
  · intro g
    exact desc_one (matrix_spec U (rho m) g)
      (geom_fixed_of_two h.gates.1.ne' h.gates.2.1.ne _ U.span.p2 g)
      (geom_fixed_of_two h.gates.1.ne' h.gates.2.1.ne _ U.span.q2 g)
  · apply desc_two (a:=3) (b:=0) (c:=0) (d:=1) (matrix_spec U (rho m) δ)
    · change act m δ _ = _
      rw [dP,←hp,combine,zero_smul,add_zero]
      abel
    · change act m δ _ = _
      simpa [combine] using dQ
    · refine ⟨!![1,0;0,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,diag₀,RingHom.mapMatrix_apply,smul_eq_mul]
  · apply desc_two (a:=1) (b:=0) (c:=2) (d:=1) (matrix_spec U (rho m) σ)
    · change act m σ _ = _
      simpa [combine] using sP
    · change act m σ _ = _
      rw [sQ,←hp,combine,two_zsmul,one_smul,add_comm]
    · refine ⟨!![0,1;0,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,up,RingHom.mapMatrix_apply,smul_eq_mul]
  · apply desc_two (a:=1) (b:=2) (c:=0) (d:=1) (matrix_spec U (rho m) τ)
    · change act m τ _ = _
      rw [tP,←hq,combine,two_zsmul,one_smul]
    · change act m τ _ = _
      simpa [combine] using tQ
    · refine ⟨!![0,0;1,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,lo,RingHom.mapMatrix_apply,smul_eq_mul]

end ReciprocalSums.EllipticCurves.TateImage
