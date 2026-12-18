import AstraTateMatrix

/-! The matrix representation detects every nontrivial action on an actual
    geometric point of 2-power order. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
open AstraShear (End)
variable {M G : Type*} [AddCommGroup M] [Group G] (U : Axes M)
  (ρ : G →* End M)

theorem rep_function {x y : ℕ → M} {a b : ℤ_[2]} (h : Rep U x a b) (g : Rep U y a b) :
    ∀ n, x n=y n := by
  intro n
  obtain ⟨i,j,hi,hj,hx⟩ := h n
  obtain ⟨r,s,hr,hs,hy⟩ := g n
  have ha := (ZMod.intCast_eq_intCast_iff_dvd_sub r i (2^n)).mp (hr.symm.trans hi)
  have hb := (ZMod.intCast_eq_intCast_iff_dvd_sub s j (2^n)).mp (hs.symm.trans hj)
  rw [← hx,← hy,coordinates_iff]
  simpa using And.intro ha hb

theorem acts_like {f g : M →+ M} {A : Mat} (hf : Describes U f A) (hg : Describes U g A)
    (n : ℕ) (x : M) (hx : (2^n:ℕ) • x=0) : f x=g x := by
  have hx' : (2^n:ℤ) • x=0 := by
    rw [show (2:ℤ)^n = ↑((2:ℕ)^n) by simp]
    rw [Nat.cast_smul_eq_nsmul ℤ,hx]
  obtain ⟨a,b,rfl⟩ := coordinates U n hx'
  have hp := rep_function U hf.1 hg.1 n
  have hq := rep_function U hf.2 hg.2 n
  change f (U.P.point n)=g (U.P.point n) at hp
  change f (U.Q.point n)=g (U.Q.point n) at hq
  unfold combine
  rw [map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,hp,hq]

def matrix : G →* Mat where
  toFun g := (matrix_exists U (ρ g)).choose
  map_one' := by
    apply matrix_unique U (matrix_exists U (ρ 1)).choose_spec
    rw [map_one]
    exact matrix_id U
  map_mul' g h := by
    apply matrix_unique U (matrix_exists U (ρ (g*h))).choose_spec
    rw [map_mul]
    exact matrix_comp U (matrix_exists U (ρ g)).choose_spec (matrix_exists U (ρ h)).choose_spec

theorem matrix_spec (g : G) : Describes U (ρ g) (matrix U ρ g) :=
  (matrix_exists U (ρ g)).choose_spec

theorem matrix_detects (g : G) (he : matrix U ρ g=1) (n : ℕ) (x : M)
    (hx : (2^n:ℕ) • x=0) : ρ g x=x := by
  have hh := matrix_spec U ρ g
  rw [he] at hh
  exact acts_like U hh (matrix_id U) n x hx

end G5.AstraTate
#print axioms G5.AstraTate.matrix
#print axioms G5.AstraTate.matrix_detects

