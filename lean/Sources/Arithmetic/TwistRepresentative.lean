import AstraTwistShift

/-!
# Nonzero coordinates for any quadratic-algebra square class

When u or v vanishes, multiplication by (1+t)² suffices. The original
representative and the new one give exactly the same local conditions.
-/
noncomputable section
namespace AstraTwisted
variable {k : Type*} [Field k] {l u v U V : k}

theorem scaled_reverse (h : Scaled l u v U V) (hn : quadNorm l U V≠0) :
    Scaled l U V u v := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  rw [sq_norm] at hn
  let N := quadNorm l a c
  have hn' : N≠0 := fun h => hn (by rw [show quadNorm l a c=0 from h];simp)
  have hg : Scaled l (sqU l u v a c) (sqV l u v a c) (u*N^2) (v*N^2) :=
    ⟨a+2*c,-c,by unfold sqU sqV N quadNorm; ring,by unfold sqV sqU N quadNorm; ring⟩
  have ht := scaled_trans hg (scaled_scalar _ _ _ N⁻¹)
  rwa [mul_assoc,mul_assoc,←mul_pow,mul_inv_cancel₀ hn',one_pow,mul_one,mul_one] at ht

variable {m a b A B : ℚ} {ℓ : ℕ}

theorem scale_everywhere (hs : Scaled (1-m) A B a b) (g : Everywhere (1-m) m ℓ a b) :
    Everywhere (1-m) m ℓ A B := by
  refine ⟨scale_local ?_ g.1,fun p _ => scale_local ?_ (g.2 p)⟩
  · exact scaled_map (Rat.castHom ℝ) hs
  exact scaled_map (Rat.castHom ℚ_[p]) hs

theorem nonzero_representative (hm : 0 < m) (hl : m<1)
    (hn : quadNorm (1-m) a b≠0) :
    ∃ A B : ℚ, A≠0 ∧ B≠0 ∧ quadNorm (1-m) A B≠0 ∧ Scaled (1-m) A B a b := by
  by_cases hz : a≠0 ∧ b≠0
  · exact ⟨a,b,hz.1,hz.2,hn,scaled_refl _ _ _⟩
  have h₀ : quadNorm (1-m) (1:ℚ) 1≠0 := by unfold quadNorm;linarith
  have hN : quadNorm (1-m) (sqU (1-m) a b 1 1) (sqV (1-m) a b 1 1)≠0 := by
    rw [sq_norm]
    exact mul_ne_zero hn (pow_ne_zero _ h₀)
  refine ⟨_,_,?_,?_,hN,scaled_reverse ⟨1,1,rfl,rfl⟩ hN⟩
  · by_cases ha : a=0
    · have hb : b≠0 := fun h => hn (by simp [quadNorm,ha,h])
      rw [show sqU (1-m) a b 1 1= -4*(1-m)*b by rw [ha];unfold sqU;ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_pos.mpr hl).ne') hb
    have hb : b=0 := by by_contra h;exact hz ⟨ha,h⟩
    rw [show sqU (1-m) a b 1 1=a*m by rw [hb];unfold sqU;ring]
    exact mul_ne_zero ha hm.ne'
  by_cases ha : a=0
  · have hb : b≠0 := fun h => hn (by simp [quadNorm,ha,h])
    rw [show sqV (1-m) a b 1 1=(8+m)*b by rw [ha];unfold sqV;ring]
    exact mul_ne_zero (by linarith) hb
  have hb : b=0 := by by_contra h;exact hz ⟨ha,h⟩
  rw [show sqV (1-m) a b 1 1=4*a by rw [hb];unfold sqV;ring]
  exact mul_ne_zero (by norm_num) ha

end AstraTwisted
#print axioms AstraTwisted.scaled_reverse
#print axioms AstraTwisted.nonzero_representative
