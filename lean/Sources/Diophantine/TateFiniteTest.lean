import DotsTateCyclo

/-! CP201. At any prescribed finite place of the profinite topology,
the odd-power Frobenius principle can match a lifted element AND
its square, with the same positive odd exponent. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraFrob G5.AstraTate G5.AstraShear Filter
open scoped Classical Topology
variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)}

theorem with_square (σ : Γ ℚ) (L : ℕ) {P Q : Γ ℚ → Prop}
    (hP : ∀ᶠ x in 𝓝 (1 : Γ ℚ), P x) (hQ : ∀ᶠ x in 𝓝 (1 : Γ ℚ), Q x) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ L<ℓ ∧ ∃ (g : Γ ℚ) (j : ℕ), AbsoluteFrob ℓ g ∧
      P ((σ^(2*j+1))⁻¹*g) ∧ Q (((σ^2)^(2*j+1))⁻¹*g^2) := by
  let S := {x : Γ ℚ | P x ∧ Q x}
  have hS : S ∈ 𝓝 1 := hP.and hQ
  obtain ⟨K,hK,hN,hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA S).mp hS
  obtain ⟨p,hp,hL,g,j,hg,he⟩ := absolute_frob_restrict K σ L
  have match_all (a b : Γ ℚ)
      (h : AlgEquiv.restrictNormalHom K b=AlgEquiv.restrictNormalHom K a) :
      P (a⁻¹*b) ∧ Q (a⁻¹*b) := by
    apply hsub
    change _ ∈ K.fixingSubgroup
    rw [←K.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  refine ⟨p,hp,hL,g,j,hg,(match_all _ _ he).1,(match_all _ _ ?_).2⟩
  rw [map_pow,he,←map_pow,←pow_mul,←pow_mul,mul_comm (2*j+1)]

theorem finite_action (U : Axes (Geom m)) (n : ℕ) :
    ∀ᶠ x : Γ ℚ in 𝓝 1, digitMat n (action U x)=1 := by
  filter_upwards [act_stabilizer (U.P.point n),act_stabilizer (U.Q.point n)] with x hp hq
  have he := matrix_equal U (matrix_spec U (rho m) x) (matrix_id U) n hp hq
  simpa only [action,map_one] using he

theorem open_fixed (z : Ω ℚ) : ∀ᶠ x : Γ ℚ in 𝓝 1, x z=z := by
  have h := stabilizer_isOpen_of_isIntegral (K:=ℚ) z
  filter_upwards [h.mem_nhds (SetLike.coe_mem (1 : MulAction.stabilizer (Γ ℚ) z))] with x hx
  exact MulAction.mem_stabilizer_iff.mp hx

theorem open_cut (χ : Quad ℚ) : ∀ᶠ x : Γ ℚ in 𝓝 1, χ x=1 :=
  (cut_open χ).mem_nhds ((cutGroup χ).one_mem)

theorem cut_test {Q : cutGroup χ → Prop} (hQ : ∀ᶠ g in 𝓝 1, Q g) :
    ∀ᶠ x : Γ ℚ in 𝓝 1, ∀ g : cutGroup χ, g.val=x → Q g := by
  rw [nhds_subtype_eq_comap,eventually_comap] at hQ
  exact hQ

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.with_square
#print axioms DotsCurve.TateImage.finite_action
#print axioms DotsCurve.TateImage.cut_test