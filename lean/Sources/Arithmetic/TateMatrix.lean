import AstraTateLimit

/-! The action of an endomorphism on the inverse limit in a coherent basis. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
open Matrix
variable {M : Type*} [AddCommGroup M] (U : Axes M)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ_[2]

def image (P : Tower M) (f : M →+ M) : Tower M where
  point n := f (P.point n)
  origin := by rw [P.origin,map_zero]
  step n := by rw [← map_add,P.step]

def Describes (f : M →+ M) (A : Mat) : Prop :=
  Rep U (fun n => f (U.P.point n)) (A 0 0) (A 1 0) ∧
  Rep U (fun n => f (U.Q.point n)) (A 0 1) (A 1 1)

theorem matrix_exists (f : M →+ M) : ∃ A : Mat, Describes U f A := by
  obtain ⟨a,b,h⟩ := rep_exists U (image U.P f)
  obtain ⟨c,d,g⟩ := rep_exists U (image U.Q f)
  exact ⟨!![a,c;b,d],h,g⟩

theorem matrix_unique {f : M →+ M} {A B : Mat} (h : Describes U f A)
    (g : Describes U f B) : A=B := by
  obtain ⟨h₁,h₂⟩ := rep_unique U h.1 g.1
  obtain ⟨h₃,h₄⟩ := rep_unique U h.2 g.2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem rep_map {f : M →+ M} {A : Mat} (h : Describes U f A)
    {x : ℕ → M} {a b : ℤ_[2]} (g : Rep U x a b) :
    Rep U (fun n => f (x n)) (A 0 0*a+A 0 1*b) (A 1 0*a+A 1 1*b) := by
  intro n
  obtain ⟨i,j,hi,hj,hx⟩ := g n
  obtain ⟨r,s,hr,hs,hP⟩ := h.1 n
  obtain ⟨t,u,ht,hu,hQ⟩ := h.2 n
  refine ⟨i*r+j*t,i*s+j*u,?_,?_,?_⟩
  · rw [map_add,map_mul,map_mul,hr,ht,hi,hj]
    push_cast
    ring
  · rw [map_add,map_mul,map_mul,hs,hu,hi,hj]
    push_cast
    ring
  · rw [combine_add,combine_mul,combine_mul,hP,hQ]
    change i • f (U.P.point n)+j • f (U.Q.point n)=f (x n)
    rw [← hx]
    unfold combine
    rw [map_add,map_zsmul,map_zsmul]

theorem matrix_comp {f g : M →+ M} {A B : Mat} (ha : Describes U f A)
    (hb : Describes U g B) : Describes U (f.comp g) (A*B) := by
  constructor
  · simpa only [Matrix.mul_apply,Fin.sum_univ_two,AddMonoidHom.comp_apply] using rep_map U ha hb.1
  · simpa only [Matrix.mul_apply,Fin.sum_univ_two,AddMonoidHom.comp_apply] using rep_map U ha hb.2

theorem matrix_id : Describes U (AddMonoidHom.id M) 1 := by
  constructor
  · intro n
    exact ⟨1,0,by simp,by simp [Matrix.one_apply],by simp [combine]⟩
  · intro n
    exact ⟨0,1,by simp [Matrix.one_apply],by simp,by simp [combine]⟩

end G5.AstraTate
#print axioms G5.AstraTate.matrix_comp
#print axioms G5.AstraTate.matrix_unique

