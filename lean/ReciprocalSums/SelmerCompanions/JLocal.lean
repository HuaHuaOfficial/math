import ReciprocalSums.SelmerCompanions.JInfinite
import ReciprocalSums.SelmerCompanions.JLocalization
import ReciprocalSums.SelmerCompanions.JMoving
import ReciprocalSums.Arithmetic.OldDescent

/-!
# Local conditions imposed by the actual two-power Selmer group

Every two-torsion valued representative with zero image in the full
geometric H¹ has a general affine representative over the base field.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer (Ω Γ ι)
open ReciprocalSums.Arithmetic.Twisted
open scoped Classical
variable {k : Type} [Field k] [CharZero k] {m D u v : k} {f : ZOne m D}

theorem Realizes.local_of_zero (hm : m≠0) (hl : m≠1) (hd : D≠0) [Infinite (Points m D)]
    (hf : f+f=0) (h : Realizes f u v) (hc : cl m D f=0) : Local (1-m) m D u v := by
  obtain ⟨R,hR⟩ := (cl_zero_iff f).mp hc
  have hb : boundary m D R=f := Subtype.ext (funext hR)
  have hfix (σ : Γ k) : act m D σ (R+R)=R+R := by
    rw [←sub_eq_zero,←boundary_apply,map_add,hb]
    exact double_val hf σ
  obtain ⟨P,x,y,hx,hx',hy,hx₀,hQ⟩ := avoid_affine hm hl hd R hfix (-(D*(1-m)))
  have hQ' := realizes_half hm hl hd hx hy hQ
  rw [map_add,boundary_base,add_zero,hb] at hQ'
  exact ⟨x,y,hx',hy,fun he => hx₀ (eq_neg_of_add_eq_zero_left he),equation.mp hx.1,
    h.compare hm hQ'⟩

section Rational
variable {m D u v : ℚ} {F : primaryZ m D}

theorem real_local (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hf : F.val+F.val=0) (h : Realizes F.val u v) (hc : primaryClass m D F ∈ SelInf m D) :
    Local ((1-m:ℚ):ℝ) m D u v := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm
  have hl' : (m:ℝ)≠1 := by exact_mod_cast hl
  have hd' : (D:ℝ)≠0 := by exact_mod_cast hd
  have hi := infinite_real hm' hl' hd'
  rw [Rat.cast_sub,Rat.cast_one]
  exact Realizes.local_of_zero hm' hl' hd'
    (by rw [←map_add,hf,map_zero]) (h.restrict (Rat.castHom ℝ)) ((selInf_mem _).mp hc).1

theorem padic_local (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hf : F.val+F.val=0) (h : Realizes F.val u v) (hc : primaryClass m D F ∈ SelInf m D)
    (p : ℕ) [Fact p.Prime] : Local ((1-m:ℚ):ℚ_[p]) m D u v := by
  have hm' : (m:ℚ_[p])≠0 := by exact_mod_cast hm
  have hl' : (m:ℚ_[p])≠1 := by exact_mod_cast hl
  have hd' : (D:ℚ_[p])≠0 := by exact_mod_cast hd
  have hi := infinite_padic hm' hl' hd'
  rw [Rat.cast_sub,Rat.cast_one]
  exact Realizes.local_of_zero hm' hl' hd'
    (by rw [←map_add,hf,map_zero]) (h.restrict (Rat.castHom ℚ_[p])) (((selInf_mem _).mp hc).2 p)

end Rational
end ReciprocalSums.SelmerCompanions
