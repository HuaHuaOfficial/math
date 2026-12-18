import AstraCycloField

/-!
A simultaneous number field for the original sample and an arbitrary finite
family of signed radicals. Only the restriction of the automorphism has to
be an involution. Stability on the generators suffices for this restriction.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint
open AstraSelmer IntermediateField

variable {I : Type} [Finite I] {m ε : ℚ} {L M : ℕ}
  {c e χ : I → ℤ}

theorem joint_field (h : DotsCurve.Sample L ε m) (hM : 0<M)
    (hχ : ∀ i, χ i = 1 ∨ χ i = -1)
    {σ : Γ ℚ} {r s w ζ z : Ω ℚ} {u : I → Ω ℚ}
    (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (hζ : IsPrimitiveRoot ζ (16*M))
    (h₁ : σ r=r) (h₂ : σ s=s) (h₃ : σ w= -w) (h₄ : σ ζ=ζ^(8*M-1))
    (hz : z^2=2) (hz' : σ z=z)
    (hu : ∀ i, (u i)^2=(c i:Ω ℚ)+(e i:Ω ℚ)*z)
    (hu' : ∀ i, σ (u i)=(χ i:Ω ℚ)*u i) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (δ : K ≃ₐ[ℚ] K)
      (R T W Z A : K) (U : I → K),
      δ^2=1 ∧ δ≠1 ∧
      R^2=(m:K) ∧ T^2=((1-m:ℚ):K) ∧ W^2=2*(1+R) ∧ IsPrimitiveRoot Z (16*M) ∧
      δ R=R ∧ δ T=T ∧ δ W= -W ∧ δ Z=Z^(8*M-1) ∧
      A^2=2 ∧ δ A=A ∧
      (∀ i, (U i)^2=(c i:K)+(e i:K)*A) ∧ ∀ i, δ (U i)=(χ i:K)*U i := by
  let S : Set (Ω ℚ) := insert r (insert s (insert w (insert ζ (insert z (Set.range u)))))
  let K := adjoin ℚ S
  have hR : r ∈ K := subset_adjoin ℚ S (by simp [S])
  have hS : s ∈ K := subset_adjoin ℚ S (by simp [S])
  have hW : w ∈ K := subset_adjoin ℚ S (by simp [S])
  have hZ : ζ ∈ K := subset_adjoin ℚ S (by simp [S])
  have hA : z ∈ K := subset_adjoin ℚ S (by simp [S])
  have hU (i : I) : u i ∈ K := subset_adjoin ℚ S (by simp [S])
  have hd : ∀ x ∈ S, σ x ∈ K ∧ σ (σ x)=x := by
    intro x hx
    simp only [S,Set.mem_insert_iff,Set.mem_range] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩
    · rw [h₁,h₁]
      exact ⟨hR,rfl⟩
    · rw [h₂,h₂]
      exact ⟨hS,rfl⟩
    · rw [h₃,map_neg,h₃,neg_neg]
      exact ⟨neg_mem hW,rfl⟩
    · rw [h₄,map_pow,h₄,←pow_mul,←sq,(cyclo_exponent hM).2,pow_add,pow_one,
        pow_mul,hζ.pow_eq_one,one_pow,mul_one]
      exact ⟨pow_mem hZ _,rfl⟩
    · rw [hz',hz']
      exact ⟨hA,rfl⟩
    rw [hu',map_mul,map_intCast,hu']
    rcases hχ i with he|he
    · rw [he, Int.cast_one, one_mul, one_mul]
      exact ⟨hU i,rfl⟩
    rw [he, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul, neg_neg]
    exact ⟨neg_mem (hU i),rfl⟩
  obtain ⟨δ,hd₂,hdv⟩ := restrict_adjoin_involution (S:=S) hd
  have hfin : S.Finite := by
    unfold S
    exact (((((Set.finite_range u).insert z).insert ζ).insert w).insert s).insert r
  let _ : Finite S := hfin
  let _ : Module.Finite ℚ K := finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let R : K := ⟨r,hR⟩
  let T : K := ⟨s,hS⟩
  let W : K := ⟨w,hW⟩
  let Z : K := ⟨ζ,hZ⟩
  let A : K := ⟨z,hA⟩
  let U : I → K := fun i => ⟨u i,hU i⟩
  let f := K.val
  have hev (x : K) : f (δ x)=σ (f x) := hdv x
  have heR : f R=r := rfl
  have heT : f T=s := rfl
  have heW : f W=w := rfl
  have heZ : f Z=ζ := rfl
  have heA : f A=z := rfl
  have heU (i : I) : f (U i)=u i := rfl
  have hwn : w≠0 := by
    intro hn
    have he : r= -1 := by linear_combination -hw/2 + w*hn/2
    apply h.gates.2.1.ne
    apply (ι ℚ).injective
    rw [←hr,he,map_one]
    ring
  refine ⟨K,inferInstance,inferInstance,δ,R,T,W,Z,A,U,hd₂,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hc
    have hh := hev W
    rw [hc,AlgEquiv.one_apply,heW,h₃] at hh
    exact hwn (by linear_combination hh/2)
  · exact f.injective (show f (R^2)=f (m:K) by rw [map_pow,map_ratCast,heR,hr];simp [ι])
  · exact f.injective (show f (T^2)=f ((1-m:ℚ):K) by
      rw [map_pow,map_ratCast,heT,hs];simp [ι])
  · exact f.injective (show f (W^2)=f (2*(1+R)) by
      rw [map_pow,map_mul,map_ofNat,map_add,map_one,heW,heR,hw])
  · exact IsPrimitiveRoot.of_map_of_injective (f:=f) (by rw [heZ];exact hζ)
      (show Function.Injective f from f.injective)
  · exact f.injective (show f (δ R)=f R by rw [hev,heR,h₁])
  · exact f.injective (show f (δ T)=f T by rw [hev,heT,h₂])
  · exact f.injective (show f (δ W)=f (-W) by rw [hev,map_neg,heW,h₃])
  · exact f.injective (show f (δ Z)=f (Z^(8*M-1)) by rw [hev,map_pow,heZ,h₄])
  · exact f.injective (show f (A^2)=f 2 by rw [map_pow,map_ofNat,heA,hz])
  · exact f.injective (show f (δ A)=f A by rw [hev,heA,hz'])
  · intro i
    exact f.injective (show f ((U i)^2)=f ((c i:K)+(e i:K)*A) by
      rw [map_pow,map_add,map_mul,map_intCast,map_intCast,heU,heA,hu])
  intro i
  exact f.injective (show f (δ (U i))=f ((χ i:K)*U i) by
    rw [hev,map_mul,map_intCast,heU,hu'])

end G5.AstraJoint
#check G5.AstraJoint.joint_field
#print axioms G5.AstraJoint.joint_field
