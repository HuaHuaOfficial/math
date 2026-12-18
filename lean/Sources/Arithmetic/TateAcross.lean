import AstraTateMatrix

/-! The covariant matrix of an additive homomorphism between
    two geometric torsion towers, potentially on different curves. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
open Matrix
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (U : Axes M) (V : Axes N) (W : Axes P)

def across (U : Axes M) (V : Axes N) (f : M →+ N) (A : Mat) : Prop :=
  Rep V (fun n => f (U.P.point n)) (A 0 0) (A 1 0) ∧
  Rep V (fun n => f (U.Q.point n)) (A 0 1) (A 1 1)

def transferTower (f : M →+ N) (t : Tower M) : Tower N where
  point n := f (t.point n)
  origin := by rw [t.origin,map_zero]
  step n := by rw [←map_add,t.step]

theorem across_exists (f : M →+ N) : ∃ A : Mat, across U V f A := by
  obtain ⟨a,b,h⟩ := rep_exists V (transferTower f U.P)
  obtain ⟨c,d,g⟩ := rep_exists V (transferTower f U.Q)
  exact ⟨!![a,c;b,d],h,g⟩

theorem across_unique {f : M →+ N} {A B : Mat}
    (h : across U V f A) (g : across U V f B) : A=B := by
  obtain ⟨h₁,h₂⟩ := rep_unique V h.1 g.1
  obtain ⟨h₃,h₄⟩ := rep_unique V h.2 g.2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem across_rep {f : M →+ N} {A : Mat} (h : across U V f A)
    {x : ℕ → M} {a b : ℤ_[2]} (g : Rep U x a b) :
    Rep V (fun n => f (x n)) (A 0 0*a+A 0 1*b) (A 1 0*a+A 1 1*b) := by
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
    rw [←hx]
    unfold combine
    rw [map_add,map_zsmul,map_zsmul]

theorem across_comp {f : M →+ N} {g : N →+ P} {A B : Mat}
    (hg : across V W g A) (hf : across U V f B) : across U W (g.comp f) (A*B) := by
  constructor
  · simpa only [Matrix.mul_apply,Fin.sum_univ_two,AddMonoidHom.comp_apply]
      using across_rep V W hg hf.1
  · simpa only [Matrix.mul_apply,Fin.sum_univ_two,AddMonoidHom.comp_apply]
      using across_rep V W hg hf.2

theorem across_double (f : M →+ M) (hf : ∀ x, f x=x+x) :
    across U U f (1+1) := by
  constructor
  · intro n
    exact ⟨2,0,by norm_num;exact map_ofNat (digits n) 2,by norm_num,
      by simp [combine,two_zsmul,hf]⟩
  · intro n
    exact ⟨0,2,by norm_num,by norm_num;exact map_ofNat (digits n) 2,
      by simp [combine,two_zsmul,hf]⟩

end G5.AstraTate
#print axioms G5.AstraTate.across_comp
#print axioms G5.AstraTate.across_double

