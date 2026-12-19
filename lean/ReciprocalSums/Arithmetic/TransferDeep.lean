import ReciprocalSums.Arithmetic.TransferOrder
import ReciprocalSums.LinearGroups.Geometric

/-! Every automorphism fixing J[2^∞] has square fixing E[2^∞].
    We use the horizontal coordinates of a half, so there is no sign
    choice in the descent and no exceptional fiber to discard. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Transfer
open ReciprocalSums.EllipticCurves WeierstrassCurve ReciprocalSums.Selmer
open ReciprocalSums.SelmerCompanions (J)
open scoped Classical
variable {K : ℕ} {m ε : ℚ} {x y : Ω ℚ} {σ : Γ ℚ}

theorem square_fixes (h : (E (ι ℚ m)).Nonsingular x y) (hx : σ x=x) :
    act m (σ^2) (.some x y h) = .some x y h := by
  have hy : (σ y)^2=y^2 := by
    have he : σ (ι ℚ m)=ι ℚ m := σ.commutes m
    rw [← map_pow,equation.mp h.1,map_mul,map_mul,map_sub,map_sub,map_one,hx,he]
  rw [act_some,Affine.Point.some.injEq,sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hx,hx]
  refine ⟨rfl,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h'|h'
  · rw [h',h']
  rw [h',map_neg,h',neg_neg]

def fixesJ (m : ℚ) (σ : Γ ℚ) : Prop :=
  ∀ (n : ℕ) (Q : ReciprocalSums.SelmerCompanions.Geom m (-1)), (2^n:ℕ) • Q=0 → ReciprocalSums.SelmerCompanions.act m (-1) σ Q=Q

theorem fix_coordinates (hf : fixesJ m σ) :
    ∀ (n : ℕ) (u v : Ω ℚ) (j : (J (ι ℚ m) (-1)).Nonsingular u v),
      (2^n:ℕ) • Affine.Point.some u v j=0 → σ u=u ∧ σ v=v := by
  have aux : ∀ (n : ℕ) (u v : Ω ℚ) (j : (J (ι ℚ m) (ι ℚ (-1))).Nonsingular u v),
      (2^n:ℕ) • Affine.Point.some u v j=0 → σ u=u ∧ σ v=v := by
    intro n u v j hj
    have h := hf n (.some u v j) hj
    rwa [ReciprocalSums.SelmerCompanions.act_some,Affine.Point.some.injEq] at h
  rwa [map_neg,map_one] at aux

theorem fix_double (hm : m≠0) (hl : m≠1) (hf : fixesJ m σ) (n : ℕ)
    (h : (E (ι ℚ m)).Nonsingular x y)
    (he : (2^n:ℕ) • Affine.Point.some x y h=0) :
    act m (σ^2) (Affine.Point.some x y h+Affine.Point.some x y h) =
      Affine.Point.some x y h+Affine.Point.some x y h := by
  by_cases hy : y=(E (ι ℚ m)).negY x y
  · rw [Affine.Point.add_self_of_Y_eq hy,act_zero]
  have hy' : y≠0 := fun e => hy (by rw [e,neg_y,neg_zero])
  have hx : x≠0 := by
    intro e
    apply pow_ne_zero 2 hy'
    rw [equation.mp h.1,e,zero_mul,zero_mul]
  let u := (x-1)*(x-ι ℚ m)/x
  have hu : x*u=(x-1)*(x-ι ℚ m) := by unfold u; field_simp
  have hn : u≠0 := by
    intro e
    apply pow_ne_zero 2 hy'
    rw [old_square h hu,e,mul_zero]
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq
    (u*(u^2-2*(-1)*(1+ι ℚ m)*u+(-1)^2*(1-ι ℚ m)^2)) (by decide : 0<2)
  have j : (J (ι ℚ m) (-1)).Nonsingular u v :=
    (ReciprocalSums.SelmerCompanions.smooth (emb_zero hm) (emb_one hl) (by norm_num)).mpr hv
  obtain ⟨hu',hv'⟩ := fix_coordinates hf n u v j (linked_torsion n h j hx hu he)
  rw [Affine.Point.add_self_of_Y_ne hy]
  apply square_fixes
  rw [old_duplicate h hy,link_horizontal h j hu hx hn,map_div₀,map_pow,map_pow,map_mul,map_ofNat,hu',hv']

theorem fix_original (hm : m≠0) (hl : m≠1) (hf : fixesJ m σ) (n : ℕ)
    (P : Geom m) (he : (2^n:ℕ) • P=0) :
    act m (σ^2) P=P := by
  obtain ⟨A,rfl⟩ := geometric_half hm hl P
  have ht : (2^(n+1):ℕ) • A=0 := by rw [pow_succ,← smul_smul,two_smul,he]
  cases A with
  | zero => rfl
  | some x y h => exact fix_double hm hl hf (n+1) h ht

theorem sample_J_deep (h : Sample K ε m) (H : Subgroup (Γ ℚ)) [H.FiniteIndex]
    (n : ℕ) : ∃ z ∈ Subgroup.derivedSeries H n, ∀ b : ℕ, 0<b →
      ∃ (k : ℕ) (x : ReciprocalSums.SelmerCompanions.Geom m (-1)), (2^k:ℕ) • x=0 ∧
        ReciprocalSums.SelmerCompanions.act m (-1) ((z : Γ ℚ)^b) x≠x := by
  obtain ⟨z,hz,ha⟩ := ReciprocalSums.Shear.sample_deep h H n
  refine ⟨z,hz,?_⟩
  intro b hb
  by_contra! hf
  obtain ⟨k,x,hx,hm⟩ := ha (b*2) (by positivity)
  rw [pow_mul] at hm
  exact hm (fix_original h.gates.1.ne' h.gates.2.1.ne hf k x hx)

end ReciprocalSums.Transfer
