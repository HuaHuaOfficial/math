import ReciprocalSums.Arithmetic.TwistedGlobal
import ReciprocalSums.Diophantine.Sample

/-!
# Projecting a companion class to the untwisted B descent

At old places the twisting factor is a square. At the new place the
global Hilbert calculation supplies precisely the missing parity. All
remaining places use the good-place B-image theorem.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Diophantine.Cover

section Field
variable {k : Type*} [Field k] {l m D u v : k}

theorem untwist (hD : D≠0) (hs : IsSquare (-D)) (h : Local l m D u v) :
    Local l m (-1) u v := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hn : z≠0 := fun he => neg_ne_zero.mpr hD (by rw [hz,he];ring)
  have he : D= -(z^2) := by rw [←hz,neg_neg]
  obtain ⟨x,y,hx,hy,hu,h,g⟩ := h
  rw [he] at hu h g
  refine ⟨x/z^2,y/z^3,div_ne_zero hx (pow_ne_zero _ hn),
    div_ne_zero hy (pow_ne_zero _ hn),?_,?_,?_⟩
  · rw [show x/z^2+ -1*l=(x+ -(z^2)*l)/z^2 by field_simp]
    exact div_ne_zero hu (pow_ne_zero _ hn)
  · field_simp
    linear_combination h
  have hg := scaled_trans g (scaled_scalar _ _ _ z⁻¹)
  rwa [show (x+ -(z^2)*l)*(z⁻¹)^2=x/z^2+ -1*l by field_simp,
    show -2* -(z^2)*(z⁻¹)^2= -2* -1 by field_simp] at hg

theorem old_B (he : l+m=1) (hn : quadNorm l u v≠0) (h : Local l m (-1) u v) :
    ReciprocalSums.Diophantine.Cover.B m (quadNorm l u v) := by
  obtain ⟨x,y,hx,hy,-,h,g⟩ := h
  have hs := (norm_over_x hn he h hy g).inv
  rw [inv_div] at hs
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hz₀ : z≠0 := fun h => div_ne_zero hx hn (by rw [hz,h];ring)
  refine Or.inr ⟨z,y,hz₀,?_⟩
  rw [←hz,mul_div_cancel₀ _ hn,show 1-m=l by linear_combination -he]
  linear_combination h

end Field

variable {m u v : ℚ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem project_norm (hm : 0 < m) (hl : m<1)
    (h : Companion (1-m) m ℓ) (hu : u≠0) (hv : v≠0)
    (hn : quadNorm (1-m) u v≠0) (g : Everywhere (1-m) m ℓ u v) :
    AllB m (quadNorm (1-m) u v) := by
  have ha := real_positive hm (sub_add_cancel 1 m) hn g
  have he := even_at_companion (sub_pos.mpr hl) hm (sub_add_cancel 1 m) h hu hv hn g
  obtain ⟨ho,hm',hl',-,-,-,hrest⟩ := h
  refine ⟨Or.inl (Real.isSquare_iff.mpr (by exact_mod_cast ha.le)),?_⟩
  intro p hp
  have hn' : quadNorm ((1-m:ℚ):ℚ_[p]) u v≠0 := by exact_mod_cast hn
  have he' : ((1-m:ℚ):ℚ_[p])+m=1 := by push_cast;ring
  have hgood (h₂ : p≠2) (ha : ‖(m:ℚ_[p])‖=1) (hb : ‖((1-m:ℚ):ℚ_[p])‖=1)
      (he : Even (padicValRat p (quadNorm (1-m) u v))) :
      ReciprocalSums.Diophantine.Cover.B (m:ℚ_[p]) (quadNorm (1-m) u v:ℚ) := by
    right
    rw [←Padic.valuation_ratCast] at he
    rw [Rat.cast_sub,Rat.cast_one] at hb
    exact (FiveTermLocal.BRep_good_iff h₂ (sub_add_cancel 1 (m:ℚ_[p])) hb ha
      (Rat.cast_ne_zero.mpr hn)).mpr he
  by_cases hp' : p=ℓ
  · subst p
    exact hgood ho hm' hl' he
  rcases hrest p hp' with hs|⟨h₂,ha,hb⟩
  · rw [cast_norm]
    exact old_B he' hn' (untwist (Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hs (g.2 p))
  apply hgood h₂ ha hb
  rw [←Padic.valuation_ratCast,cast_norm]
  exact (local_good h₂ he' ha hb (ReciprocalSums.HilbertSymbols.outside_unit hp') (Rat.cast_ne_zero.mpr hu)
    (Rat.cast_ne_zero.mpr hv) hn' (g.2 p)).1

end ReciprocalSums.Arithmetic.Twisted
