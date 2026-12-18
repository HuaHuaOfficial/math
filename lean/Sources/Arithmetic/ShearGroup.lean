import AstraShearLie

/-! Multiplicative commutators in a possibly noncommutative ring. -/
set_option autoImplicit false
namespace G5.AstraShear
variable {R G : Type*} [Ring R] [Group G]
variable {ρ : G →* R} {g h : G} {d e : ℕ} {A B : R}

def word (g h : G) : G := g*h*(h*g)⁻¹

theorem expand_mul (d e : ℕ) (A B : R) :
    (1+d • A)*(1+e • B) = 1 + (d • A + e • B) + (d*e) • (A*B) := by
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  abel

theorem scale_lie (d e : ℕ) (A B : R) :
    lie (1+d • A) (1+e • B) = (d*e) • lie A B := by
  unfold lie
  rw [expand_mul,expand_mul,smul_sub,mul_comm e d]
  abel

theorem expand_word (hg : ρ g = 1+d • A) (hh : ρ h = 1+e • B) :
    ρ (word g h) = 1+(d*e) • (lie A B * ρ ((h*g)⁻¹)) := by
  have hi : ρ (h*g) * ρ ((h*g)⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  calc
    _ = 1 + (ρ (g*h) - ρ (h*g)) * ρ ((h*g)⁻¹) := by
      rw [word,map_mul,sub_mul,hi]
      abel
    _ = _ := by
      rw [map_mul,map_mul,hg,hh,← lie,scale_lie,smul_mul_assoc]

theorem inv_four (hd : 4∣d) (he : 4∣e) (hg : ρ g = 1+d • A)
    (hh : ρ h = 1+e • B) : ∃ D : R, ρ ((h*g)⁻¹) = 1+(4:ℕ) • D := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,rfl⟩ := he
  let X := b • B + a • A + (b * (4*a)) • (B*A)
  have hm : ρ (h*g) = 1+(4:ℕ) • X := by
    rw [map_mul,hh,hg,expand_mul,mul_assoc 4 b]
    simp only [X,smul_add,smul_smul,add_assoc]
  have hi : ρ (h*g) * ρ ((h*g)⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [hm,add_mul,one_mul,smul_mul_assoc] at hi
  refine ⟨-(X*ρ ((h*g)⁻¹)),?_⟩
  rw [smul_neg,← sub_eq_add_neg]
  exact eq_sub_of_add_eq hi

end G5.AstraShear
#print axioms G5.AstraShear.expand_word
#print axioms G5.AstraShear.inv_four

