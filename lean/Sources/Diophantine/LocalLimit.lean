import DotsCountedDetection

/-! CP221. Actual limits of Frobenius, of its square on the cut,
and of the anticyclotomic twist. This establishes the vanishing
of the unramified local differential at the selected sequence. -/
noncomputable section
namespace DotsCurve.TateImage

open AstraSelmer G5.AstraTate Center Evaluation Horizontal Filter IsLocalRing
open scoped Classical Topology
variable {I B R : Type*} [CommMonoid B] [CommRing R] [IsLocalRing R]
    {p n : ℕ} {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ} {U : Axes (Geom m)}
    {u : Ultrafilter I} {ν b q : I → ℕ} {γ : I → Γ ℚ}

theorem digit_limit {f : I → T} {A : T}
    (hν : Tendsto ν (u:Filter I) atTop)
    (he : ∀ i, digitMat (ν i) (f i) = digitMat (ν i) A) : ultra u f=A := by
  apply Matrix.ext
  intro i j
  have ht : Tendsto (fun a => f a i j) (u:Filter I) (𝓝 ((ultra u f) i j)) :=
    ((show Continuous (fun M : T => M i j) by fun_prop).tendsto _).comp (ultra_tendsto u f)
  apply tendsto_nhds_unique ht
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨d,hd⟩ := PadicInt.exists_pow_neg_lt 2 ha
  filter_upwards [hν.eventually (eventually_ge_atTop d)] with x hx
  refine lt_of_le_of_lt ?_ hd
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow]
  have ht' : f x i j-A i j ∈ Ideal.span {(2:ℤ_[2])^(ν x)} := by
    have hs := PadicInt.ker_toZModPow (p:=2) (ν x)
    rw [Nat.cast_ofNat] at hs
    rw [←hs,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact congrArg (fun L => L i j) (he x)
  rw [Ideal.mem_span_singleton] at ht' ⊢
  exact dvd_trans (pow_dvd_pow _ hx) ht'

theorem RealBase.prime_limit (d : RealBase m U χ τ)
    (hν : Tendsto ν (u:Filter I) atTop)
    (h : ∀ i, Auxiliary U χ τ p (ν i) (b i) (q i) (γ i)) :
    limit u (action U) γ=action U τ ∧
    limit u (overCut U χ) (atSquare χ γ)=1 := by
  have he : limit u (action U) γ=action U τ :=
    digit_limit hν (fun i => (h i).close)
  refine ⟨he,?_⟩
  have hh : limit u (overCut U χ) (atSquare χ γ)=limit u (action U) (γ^2) := by
    change ultra u _ = ultra u _
    congr 1
  rw [hh,map_pow,he,←map_pow,d.real.order,map_one]

theorem RealBase.scalar_square (d : RealBase m U χ τ)
    {θ : cutGroup χ →* B} (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    (g : Γ ℚ) (hg : χ g= -1) : θ (squareAt χ g)=1 := by
  let η : cutGroup χ := ⟨τ⁻¹*g,by
    change χ (τ⁻¹*g)=1
    rw [map_mul,map_inv,d.outside,hg,inv_mul_cancel]⟩
  have he : τ*η.val=g := mul_inv_cancel_left τ g
  rw [←he,square_ident d.real.order,map_mul,mul_comm,ha]

theorem RealBase.finite_trivial (d : RealBase m U χ τ)
    (hν : Tendsto ν (u:Filter I) atTop)
    (h : ∀ i, Auxiliary U χ τ p (ν i) (b i) (q i) (γ i))
    (π : ArithmeticFiber n →+* ResidueField R)
    {θ : cutGroup χ →* B} (φ : (I → B) →* ResidueField R)
    (ha : ∀ g, θ g*θ (reflect χ τ g)=1) :
    representation u π U θ φ (atSquare χ γ)=1 := by
  have he : each θ (atSquare χ γ)=1 :=
    funext fun i => d.scalar_square ha (γ i) (h i).sign
  rw [representation,twist_apply,weight,MonoidHom.comp_apply,he,map_one,
    (d.prime_limit hν h).2,map_one,one_smul]

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.RealBase.prime_limit
#print axioms DotsCurve.TateImage.RealBase.finite_trivial