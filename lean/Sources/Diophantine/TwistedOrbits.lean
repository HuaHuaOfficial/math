import DotsEvaluationSwitch
import DotsTatePure

/-! CP189. Any scalar twist of a characteristic-zero two-plane
containing the two indicated level-four shears satisfies the orbit
test. For an anticyclotomic twist the determinant test is exact. -/
noncomputable section
namespace DotsCurve.TateImage
open Evaluation Matrix
variable {G k : Type*} [Group G] [Field k] (ψ : G →* k) (ι : ℤ_[2] →+* k)
    (ρ : G →* T)

def twist : G →* M k where
  toFun g := ψ g • ι.mapMatrix (ρ g)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,map_mul,map_mul,Matrix.smul_mul,Matrix.mul_smul,mul_smul]

theorem twist_apply (g : G) : twist ψ ι ρ g=ψ g • ι.mapMatrix (ρ g) := rfl

theorem nonzero (g : G) : ψ g ≠ 0 := ((Group.isUnit g).map ψ).ne_zero

theorem twist_distinct {σ : G ≃* G} {g : G} (hd : (ρ g).det=(ρ (σ g)).det)
    (ha : ψ g*ψ (σ g)=1) (hh : ψ g^4 ≠ 1) :
    (twist ψ ι ρ g).det ≠ (twist ψ ι ρ (σ g)).det := by
  have hu := ((Group.isUnit (σ g)).map (Matrix.detMonoidHom.comp ρ)).map ι
  have hd' : ι (ρ (σ g)).det ≠ 0 := hu.ne_zero
  intro he
  rw [twist_apply,twist_apply,Matrix.det_smul,Matrix.det_smul,←RingHom.map_det,
    ←RingHom.map_det,hd,Fintype.card_fin] at he
  have hs := mul_right_cancel₀ hd' he
  apply hh
  rw [show ψ g^4=ψ g^2*ψ g^2 by ring]
  calc
    _ = ψ g^2 * ψ (σ g)^2 := by rw [hs]
    _ = 1 := by rw [←mul_pow,ha,one_pow]

def upper : T := !![1,4;0,1]
def lower : T := !![1,0;4,1]

theorem upper_test : Near 2 upper ∧ upper.det=1 := by
  refine ⟨⟨!![0,1;0,0],?_⟩,by simp [upper,Matrix.det_fin_two]⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [upper,smul_eq_mul]

theorem lower_test : Near 2 lower ∧ lower.det=1 := by
  refine ⟨⟨!![0,0;1,0],?_⟩,by simp [lower,Matrix.det_fin_two]⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [lower,smul_eq_mul]

theorem twist_orbits [CharZero k] (hu : ∃ a, ρ a=upper) (hl : ∃ b, ρ b=lower) :
    Orbits (twist ψ ι ρ) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hl
  intro x hx w hw
  by_contra! h
  have hz (g : G) : w ⬝ᵥ ((ι.mapMatrix (ρ g)) *ᵥ x) = 0 := by
    have he := h g
    rw [twist_apply,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (nonzero ψ g)
  have h₀ := hz 1
  have h₁ := hz a
  have h₂ := hz b
  rw [map_one,map_one,Matrix.one_mulVec] at h₀
  simp [dotProduct,Fin.sum_univ_two] at h₀
  simp [ha,hb,upper,lower,map_ofNat,RingHom.mapMatrix_apply,Matrix.mulVec,Fin.sum_univ_two,dotProduct] at h₁ h₂
  have h₃ : w 0*x 1=0 := by linear_combination (h₁-h₀)/4
  have h₄ : w 1*x 0=0 := by linear_combination (h₂-h₀)/4
  apply hw
  by_cases hx₀ : x 0=0
  · have hx₁ : x 1 ≠ 0 := by
      intro h'
      exact hx (funext fun i => by fin_cases i <;> assumption)
    rw [hx₀,mul_zero,zero_add] at h₀
    have ha' := (mul_eq_zero.mp h₃).resolve_right hx₁
    have hb' := (mul_eq_zero.mp h₀).resolve_right hx₁
    exact funext fun i => by fin_cases i <;> assumption
  have hb' := (mul_eq_zero.mp h₄).resolve_right hx₀
  rw [hb',zero_mul,add_zero] at h₀
  have ha' := (mul_eq_zero.mp h₀).resolve_right hx₀
  exact funext fun i => by fin_cases i <;> assumption

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.twist_orbits
#print axioms DotsCurve.TateImage.twist_distinct