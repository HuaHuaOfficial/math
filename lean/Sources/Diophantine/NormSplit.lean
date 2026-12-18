import DotsEigenProduct

/-! A square root of a norm witness gives a continuous splitting
directly. The quadratic cross term converts the reverse cup order
back to the order used in the obstruction tower. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {H : Subgroup (Γ k)}
    {q r : Γ k → Scalar} {x y z : Ω k}

def target (y z : Ω k) (a : Scalar) : Ω k := if a=0 then z else y/z

omit [CharZero k] in
theorem target_ne (hy : y≠0) (hz : z≠0) (a : Scalar) : target y z a≠0 := by
  unfold target
  split
  · exact hz
  exact div_ne_zero hy hz

omit [CharZero k] in
theorem target_action (σ : Γ k) (a b u v : Scalar) (hy : y≠0) (hz : z≠0)
    (he : σ y=sgnB k u*y) (ht : σ z=sgnB k b*target y z a) :
    σ (target y z v)=sgnB k (b+u*v)*target y z (a+v) := by
  rcases bit_dichotomy v with rfl | rfl
  · simpa [target] using ht
  have hsn : sgnB k b≠0 := by unfold sgnB;split <;> simp
  rw [mul_one,sgnB_add]
  rcases bit_dichotomy a with rfl | rfl
  · simp [target] at ht ⊢
    rw [he,ht]
    field_simp
    simp [sgnB_sq]
  simp [target,show (1:Scalar)+1=0 by rfl] at ht ⊢
  rw [he,ht]
  field_simp
  simp [sgnB_sq]

omit [CharZero k] in
theorem eval_lc (z : Ω k) : Loc (fun σ : Γ k => σ z) := by
  intro σ
  have h : ∀ᶠ τ : Γ k in 𝓝 1, τ z=z :=
    (stabilizer_isOpen_of_isIntegral (K:=k) z).mem_nhds (MulAction.stabilizer (Γ k) z).one_mem
  have ht : Tendsto (fun τ : Γ k => σ⁻¹*τ) (𝓝 σ) (𝓝 1) := by
    have hu : Continuous (fun τ : Γ k => σ⁻¹*τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using hu.continuousAt (x:=σ)
  filter_upwards [ht.eventually h] with τ he
  simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg σ he

theorem witness_split (hq : CharOn H q) (hr : CharOn H r)
    (hy : Eigen H r y) (hz : z≠0)
    (ht : ∀ σ∈H, (σ z)^2=(target y z (q σ))^2) :
    SplitOn H (fun σ τ => q σ*r τ) := by
  let b := fun σ : Γ k => if σ z=target y z (q σ) then (0:Scalar) else 1
  have he (σ) (hσ : σ∈H) : σ z=sgnB k (b σ)*target y z (q σ) := by
    by_cases h : σ z=target y z (q σ)
    · simp [b,h,sgnB]
    have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp (ht σ hσ)).resolve_left h
    rw [show b σ=1 by simp [b,h]]
    simpa [sgnB] using hn
  have hc (σ) (hσ : σ∈H) (τ) (hτ : τ∈H) : b (σ*τ)=b τ+(b σ+r σ*q τ) := by
    apply sgnB_inj (k:=k)
    apply mul_right_cancel₀ (target_ne hy.1 hz (q (σ*τ)))
    rw [←he _ (H.mul_mem hσ hτ),AlgEquiv.mul_apply,he τ hτ,map_mul,sgnB_map,
      target_action σ (q σ) (b σ) (r σ) (q τ) hy.1 hz (hy.2 σ hσ) (he σ hσ),
      hq.2 _ hσ _ hτ,sgnB_add (b τ) (b σ+r σ*q τ),mul_assoc]
  refine ⟨fun σ => b σ+q σ*r σ,?_,?_⟩
  · intro σ
    filter_upwards [hq.1 σ,hr.1 σ,eval_lc z σ] with τ hτ hτ' eq
    unfold b
    rw [hτ,hτ',eq]
  intro σ hσ τ hτ
  dsimp only
  rw [hc σ hσ τ hτ,hq.2 _ hσ _ hτ,hr.2 _ hσ _ hτ]
  linear_combination twice_bit (q σ*r τ)+twice_bit (q τ*r σ)

theorem split_of_norm (hq : CharOn H q) (hr : CharOn H r)
    (hx : Eigen H q x) (hy : Eigen H r y) (h : NormPoint H x y) :
    SplitOn H (fun σ τ => q σ*r τ) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u+x*v) (show 0<(2:ℕ) by decide)
  have hz' : z^2*(u-x*v)=y^2 := by rw [hz,←he];ring
  have hz0 : z≠0 := by
    intro h0
    apply pow_ne_zero 2 hy.1
    rw [←hz',h0,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
  apply witness_split hq hr hy hz0
  intro σ hσ
  rw [←map_pow,hz,map_add,map_mul,hu _ hσ,hv _ hσ,hx.2 _ hσ]
  rcases bit_dichotomy (q σ) with h|h
  · simp [h,target,sgnB,hz]
  simp only [h,sgnB,target,one_ne_zero,ite_false,one_mul,neg_mul,←sub_eq_add_neg]
  rw [div_pow,←hz',mul_div_cancel_left₀ _ (pow_ne_zero _ hz0)]

end DotsCurve.Tower
#print axioms DotsCurve.Tower.witness_split
#print axioms DotsCurve.Tower.split_of_norm
