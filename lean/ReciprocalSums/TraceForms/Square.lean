import ReciprocalSums.TraceForms.Descent
/-! The signed descent has a stronger, order-free form. Keep the
actual square class, not just its sign. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.Diophantine.Trace.Square
open Polynomial
variable {F : Type*} [Field F] {p f b : F[X]}

def tag (f : F[X]) : F := f.eval 0 * f.leadingCoeff
def Witness (p : F[X]) (a : F) : Prop :=
  IsSquare a ∨ ∃ q y : F, q≠0 ∧ y^2=a*q^2*p.eval (-(a*q^2))

theorem scale {a d : F} (h : Witness p d) {z : F} (hz : z≠0)
    (he : d=a*z^2) : Witness p a := by
  rcases h with h|⟨q,y,hq,hy⟩
  · obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq d).mp h
    left
    apply (isSquare_iff_exists_sq a).mpr
    exact ⟨u/z, by rw [div_pow,←hu,he];field_simp⟩
  right
  exact ⟨z*q,y,mul_ne_zero hz hq,by rw [hy,he,mul_pow,←mul_assoc a]⟩

lemma lc_class (hp : p.leadingCoeff=1) (hd : p.natDegree=2) (b : F[X]) :
    ∃ z : F, z≠0 ∧ (X*p+b^2).leadingCoeff=z^2 := by
  have hn : p≠0 := leadingCoeff_ne_zero.mp (by rw [hp];exact one_ne_zero)
  have hdeg : (X*p).natDegree=3 := by
    rw [natDegree_mul X_ne_zero hn,natDegree_X,hd]
  rcases lt_or_ge (b^2).natDegree 3 with h|h
  · have hx : (b^2).degree < (X*p).degree := degree_lt_degree (by omega)
    refine ⟨1,one_ne_zero,?_⟩
    simp [leadingCoeff_add_of_degree_lt' hx,hp]
  have hx : (X*p).natDegree < (b^2).natDegree := by
    rw [natDegree_pow] at h ⊢
    omega
  have hb : b≠0 := by rintro rfl;simp at h
  exact ⟨_,leadingCoeff_ne_zero.mpr hb,by
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hx),leadingCoeff_pow]⟩

lemma tag_mul (f g : F[X]) : tag (f*g)=tag f * tag g := by
  simp only [tag,eval_mul,leadingCoeff_mul]
  ring

lemma mod_class (hd : f ∣ X*p+b^2) :
    f ∣ X*p+(b % f)^2 := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨g - b/f*(b + b%f),?_⟩
  have h : b%f + f*(b/f)=b := EuclideanDomain.mod_add_div b f
  calc
    X*p+(b % f)^2 = X*p+b^2-(f*(b/f))*(b+b%f) := by
      rw [show f*(b/f)=b-b%f by exact eq_sub_of_add_eq' h]
      ring
    _ = f*(g - b/f*(b + b%f)) := by rw [hg]; ring

lemma tag_ne {f : F[X]} (h : tag f≠0) : f≠0 := by
  rintro rfl
  simp [tag] at h

theorem pair (hp : p.leadingCoeff=1) (hd : p.natDegree=2)
    {r:F} (hr : r≠0) (he : p.eval 0=r^2)
    (hf : tag f≠0) (hv : f ∣ X*p+b^2) :
    ∃ (g : F[X]) (z : F), z≠0 ∧ tag (f*g)=z^2 ∧ g ∣ X*p+b^2 ∧
      f.natDegree+g.natDegree ≤ (X*p+b^2).natDegree := by
  obtain ⟨z,hz,hl⟩ := lc_class hp hd b
  obtain ⟨c,hc⟩ := hv
  have hn : c≠0 := by
    rintro rfl
    simp [hc] at hl
    exact pow_ne_zero 2 hz hl.symm
  have hD : (X*p+b^2).natDegree=f.natDegree+c.natDegree := by
    rw [hc,natDegree_mul (tag_ne hf) hn]
  rcases eq_or_ne (b.eval 0) 0 with hb|hb
  · have hh : (f*c).eval 0=0 := by simp [←hc,hb]
    rw [eval_mul] at hh
    have h₀ : f.eval 0≠0 := (mul_ne_zero_iff.mp hf).1
    obtain ⟨g,rfl⟩ := (X_dvd_iff (f:=c)).mpr (by
      rw [coeff_zero_eq_eval_zero]
      exact (mul_eq_zero.mp hh).resolve_left h₀)
    obtain ⟨u,rfl⟩ := (X_dvd_iff (f:=b)).mpr (by rw [coeff_zero_eq_eval_zero];exact hb)
    have hx : p+X*u^2=f*g := by
      apply mul_left_cancel₀ (X_ne_zero (R:=F))
      linear_combination hc
    have hg : g≠0 := by rintro rfl;simp at hn
    refine ⟨g,r*z,mul_ne_zero hr hz,?_,⟨f*X,by rw [hc];ring⟩,?_⟩
    · have hl' : (f*g).leadingCoeff=z^2 := by simpa [hc] using hl
      rw [tag,hl',←hx,eval_add,he,mul_pow]
      simp
    rw [hD,natDegree_mul X_ne_zero hg]
    omega
  refine ⟨c,b.eval 0*z,mul_ne_zero hb hz,?_,⟨f,hc.trans (mul_comm _ _)⟩,hD.ge⟩
  rw [tag,←hc,hl,mul_pow]
  simp

end ReciprocalSums.Diophantine.Trace.Square
