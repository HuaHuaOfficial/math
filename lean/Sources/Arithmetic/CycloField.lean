import AstraCycloQuartic

/-!
# The finite number field carrying the quartic involution

We use exactly the four generators and restrict the automorphism by
adjoin induction. The order-two assertion is needed on the whole finite
field, even though the lift on the algebraic closure can have larger order.
-/
noncomputable section
namespace AstraSelmer
open IntermediateField

variable {S : Set (Ω ℚ)} {σ : Γ ℚ}

theorem stable_adjoin_involution
    (h : ∀ x ∈ S, σ x ∈ adjoin ℚ S ∧ σ (σ x)=x)
    {x : Ω ℚ} (hx : x ∈ adjoin ℚ S) :
    σ x ∈ adjoin ℚ S ∧ σ (σ x)=x := by
  refine adjoin_induction ℚ (s:=S) (motive:=fun z _ => σ z ∈ adjoin ℚ S ∧ σ (σ z)=z)
    h ?_ ?_ ?_ ?_ hx
  · intro a
    rw [σ.commutes,σ.commutes]
    exact ⟨(adjoin ℚ S).algebraMap_mem a,rfl⟩
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx.2,hy.2]
    exact ⟨add_mem hx.1 hy.1,rfl⟩
  · intro x _ hx
    rw [map_inv₀,map_inv₀,hx.2]
    exact ⟨inv_mem hx.1,rfl⟩
  intro x y _ _ hx hy
  rw [map_mul,map_mul,hx.2,hy.2]
  exact ⟨mul_mem hx.1 hy.1,rfl⟩

theorem restrict_adjoin_involution
    (h : ∀ x ∈ S, σ x ∈ adjoin ℚ S ∧ σ (σ x)=x) :
    ∃ δ : adjoin ℚ S ≃ₐ[ℚ] adjoin ℚ S, δ^2=1 ∧
      ∀ x : adjoin ℚ S, (δ x : Ω ℚ) = σ (x : Ω ℚ) := by
  let f : adjoin ℚ S → adjoin ℚ S :=
    fun x => ⟨σ x.val, (stable_adjoin_involution h x.property).1⟩
  have hf : Function.Involutive f := fun x => Subtype.ext
    (stable_adjoin_involution h x.property).2
  let δ : adjoin ℚ S ≃ₐ[ℚ] adjoin ℚ S :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      commutes' := fun a => Subtype.ext (σ.commutes a) }
  refine ⟨δ,?_,fun _ => rfl⟩
  rw [sq]
  apply AlgEquiv.ext
  intro x
  exact hf x

variable {m ε : ℚ} {L M : ℕ}

theorem sample_involution (h : DotsCurve.Sample L ε m) (hM : 0<M) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (δ : K ≃ₐ[ℚ] K) (r s w ζ : K),
      δ^2=1 ∧ δ≠1 ∧
      r^2=(m:K) ∧ s^2=((1-m:ℚ):K) ∧ w^2=2*(1+r) ∧ IsPrimitiveRoot ζ (16*M) ∧
      δ r=r ∧ δ s=s ∧ δ w= -w ∧ δ ζ=ζ^(8*M-1) := by
  obtain ⟨σ,r,s,w,ζ,hr,hs,hw,hζ,h₁,h₂,h₃,h₄⟩ := sample_cyclo_quartic h hM
  let S : Set (Ω ℚ) := {r,s,w,ζ}
  let K := adjoin ℚ S
  have hR : r ∈ K := subset_adjoin ℚ S (by simp [S])
  have hS : s ∈ K := subset_adjoin ℚ S (by simp [S])
  have hW : w ∈ K := subset_adjoin ℚ S (by simp [S])
  have hZ : ζ ∈ K := subset_adjoin ℚ S (by simp [S])
  have hd : ∀ x ∈ S, σ x ∈ K ∧ σ (σ x)=x := by
    intro x hx
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [h₁,h₁]
      exact ⟨hR,rfl⟩
    · rw [h₂,h₂]
      exact ⟨hS,rfl⟩
    · rw [h₃,map_neg,h₃,neg_neg]
      exact ⟨neg_mem hW,rfl⟩
    rw [h₄,map_pow,h₄,←pow_mul,←sq,(cyclo_exponent hM).2,pow_add,pow_one,
      pow_mul,hζ.pow_eq_one,one_pow,mul_one]
    exact ⟨pow_mem hZ _,rfl⟩
  obtain ⟨δ,hd₂,hdv⟩ := restrict_adjoin_involution (S:=S) hd
  let _ : Finite S := by unfold S; infer_instance
  let _ : Module.Finite ℚ K := finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let R : K := ⟨r,hR⟩
  let T : K := ⟨s,hS⟩
  let W : K := ⟨w,hW⟩
  let Z : K := ⟨ζ,hZ⟩
  let e := K.val
  have hev (x : K) : e (δ x)=σ (e x) := hdv x
  have heR : e R=r := rfl
  have heT : e T=s := rfl
  have heW : e W=w := rfl
  have heZ : e Z=ζ := rfl
  have hwn : w≠0 := by
    intro hn
    have he : r= -1 := by linear_combination -hw/2 + w*hn/2
    apply h.gates.2.1.ne
    apply (ι ℚ).injective
    rw [←hr,he,map_one]
    ring
  refine ⟨K,inferInstance,inferInstance,δ,R,T,W,Z,hd₂,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hc
    have hh := hev W
    rw [hc,AlgEquiv.one_apply,heW,h₃] at hh
    exact hwn (by linear_combination hh/2)
  · exact e.injective (show e (R^2)=e (m:K) by rw [map_pow,map_ratCast,heR,hr];simp [ι])
  · exact e.injective (show e (T^2)=e ((1-m:ℚ):K) by
      rw [map_pow,map_ratCast,heT,hs];simp [ι])
  · exact e.injective (show e (W^2)=e (2*(1+R)) by
      rw [map_pow,map_mul,map_ofNat,map_add,map_one,heW,heR,hw])
  · exact IsPrimitiveRoot.of_map_of_injective (f:=e) (by rw [heZ];exact hζ)
      (show Function.Injective e from e.injective)
  · exact e.injective (show e (δ R)=e R by rw [hev,heR,h₁])
  · exact e.injective (show e (δ T)=e T by rw [hev,heT,h₂])
  · exact e.injective (show e (δ W)=e (-W) by rw [hev,map_neg,heW,h₃])
  exact e.injective (show e (δ Z)=e (Z^(8*M-1)) by rw [hev,map_pow,heZ,h₄])

end AstraSelmer
#print axioms AstraSelmer.restrict_adjoin_involution
#print axioms AstraSelmer.sample_involution
