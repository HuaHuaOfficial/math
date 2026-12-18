import AstraTateBottom
import AstraTateOdd

/-! A single finite Tate level excludes trace 2 throughout the
    odd-power orbit. The determinant itself remains unchanged. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
open Matrix DotsCurve AstraSelmer
variable {K : ℕ} {m ε : ℚ} (h : Sample K ε m)

theorem trace_separated (σ : Γ ℚ) (hd : (J_matrix h σ).det=1)
    (ht : (J_matrix h σ).trace≠2) :
    ∃ k : ℕ, ∀ j : ℕ, (J_matrix h (σ^(2*j+1))).det=1 ∧
      digits k (J_matrix h (σ^(2*j+1))).trace≠2 := by
  obtain ⟨k,hk⟩ : ∃ k, digits k (J_matrix h σ).trace≠2 := by
    by_contra! hn
    apply ht
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_ofNat]
    exact hn i
  refine ⟨k,fun j => ?_⟩
  rw [map_pow,Matrix.det_pow,hd,one_pow]
  exact ⟨rfl,trace_digit _ hd (J_trace_two h σ) k hk j⟩

theorem prescribed_orbit (H : Subgroup (Γ ℚ)) [H.FiniteIndex] {B : Type*} [Group B]
    (π : H →* B) (hb : Group.IsSolvable π.range) (σ : Γ ℚ)
    (hd : (J_matrix h σ).det=1) :
    ∃ δ : H, π δ=1 ∧ ∃ k : ℕ, ∀ j : ℕ, (J_matrix h ((σ*δ.val)^(2*j+1))).det=1 ∧
      digits k (J_matrix h ((σ*δ.val)^(2*j+1))).trace≠2 := by
  obtain ⟨δ,hδ,he,ht⟩ := fixed_action h H π hb σ
  exact ⟨δ,hδ,trace_separated h _ (he.trans hd) ht⟩

open scoped Topology
theorem J_continuous : Continuous (J_matrix h) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro σ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [J_finite_open h n σ] with τ he
  have e : digits n (J_matrix h τ i j)=digits n (J_matrix h σ i j) :=
    congrArg (fun A => A i j) he
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]
  exact e

end G5.AstraTate
#print axioms G5.AstraTate.trace_separated
#print axioms G5.AstraTate.prescribed_orbit
#print axioms G5.AstraTate.J_continuous

