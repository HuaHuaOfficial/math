import DotsTateCyclo

/-! CP202. An odd power of τ η has the same trace, the same
quadratic sign and the same action on dyadic roots of unity as τ.
Its square over the cut is an odd power of σ(η)η, not of η. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraFrob G5.AstraTate Filter
open scoped Classical Topology
variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {η : cutGroup χ} {n : ℕ} {ζ : Ω ℚ}

def squareAt (χ : Quad ℚ) (g : Γ ℚ) : cutGroup χ :=
  ⟨g^2,by change χ (g^2)=1; rw [pow_two,map_mul,Int.units_mul_self]⟩

theorem square_ident (hτ : τ^2=1) (η : cutGroup χ) :
    squareAt χ (τ*η.val)=reflect χ τ η * η := by
  apply Subtype.ext
  change (τ*η.val)^2 = (reflect χ τ η).val * η.val
  have hi : τ⁻¹=τ := inv_eq_of_mul_eq_one_right (by rw [←pow_two,hτ])
  rw [reflect_val,hi,pow_two]
  simp only [mul_assoc]

theorem odd_image {A : Type*} [Monoid A] {a : A} (ha : a^2=1) (j : ℕ) :
    a^(2*j+1)=a := by rw [pow_succ,pow_mul,ha,one_pow,one_mul]

theorem odd_cut (d : Base m U χ τ) (η : cutGroup χ) (j : ℕ) :
    χ ((τ*η.val)^(2*j+1)) = -1 := by
  have he : χ η.val=1 := η.property
  rw [map_pow,map_mul,d.outside,he,mul_one,odd_image (by norm_num)]

theorem odd_action (d : Base m U χ τ) (hη : overCut U χ η=1) (j : ℕ) :
    action U ((τ*η.val)^(2*j+1))=action U τ := by
  change action U η.val=1 at hη
  rw [map_pow,map_mul,hη,mul_one,odd_image (by rw [←map_pow,d.order,map_one])]

theorem odd_inv {σ : Γ ℚ} (hz : σ ζ*ζ=1) (j : ℕ) :
    (σ^(2*j+1)) ζ*ζ=1 := by
  have hi : σ ζ=ζ⁻¹ := eq_inv_of_mul_eq_one_left hz
  have hs : (σ^2) ζ=ζ := by rw [pow_two,AlgEquiv.mul_apply,hi,map_inv₀,hi,inv_inv]
  have hp (k : ℕ) : ((σ^2)^k) ζ=ζ := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k hk => rw [pow_succ,AlgEquiv.mul_apply,hs,hk]
  rw [pow_succ',pow_mul,AlgEquiv.mul_apply,hp,hz]

theorem odd_cyclo (hτ : RealConj τ) (hη : cyclo η.val=1)
    (hz : ζ ^ (2^n)= -1) (j : ℕ) : ((τ*η.val)^(2*j+1)) ζ * ζ = 1 := by
  apply odd_inv
  rw [AlgEquiv.mul_apply,cyclo_fixed hη (full_turn hz)]
  exact hτ.inv_root (by positivity) (full_turn hz)

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.square_ident
#print axioms DotsCurve.TateImage.odd_action
#print axioms DotsCurve.TateImage.odd_cyclo