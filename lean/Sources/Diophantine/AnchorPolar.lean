import DotsQuadAnchor
import Mathlib.Tactic.LinearCombination

/-! Homogeneous identities for the Vieta involution. -/
namespace DotsLift.Chord
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Tri (R : Type*) := R × R × R

def sum (A : Tri R) := A.1 + A.2.1 + A.2.2
def dual (A : Tri R) := A.1*A.2.1 + A.2.1*A.2.2 + A.2.2*A.1
def form (h : R) (A : Tri R) := sum A * dual A - h * (A.1 * A.2.1 * A.2.2)
def coeff (h x y z : R) := x*y+y*z+z*x+(x+y+z)*(y+z)-h*y*z
def dot (A B : Tri R) := A.1*B.1 + A.2.1*B.2.1 + A.2.2*B.2.2
def rot (A : Tri R) : Tri R := (A.2.1,A.2.2,A.1)
def grad (h : R) (A : Tri R) : Tri R :=
  (coeff h A.1 A.2.1 A.2.2, coeff h A.2.1 A.2.2 A.1, coeff h A.2.2 A.1 A.2.1)
def pol (h : R) (A B : Tri R) := dot (grad h A) B
def mix (s t : R) (A B : Tri R) : Tri R :=
  (s*A.1+t*B.1,s*A.2.1+t*B.2.1,s*A.2.2+t*B.2.2)
def scale (s : R) (A : Tri R) : Tri R := (s*A.1,s*A.2.1,s*A.2.2)
def turn (h : R) (A B : Tri R) : Tri R := mix (pol h B A) (-pol h A B) A B

variable (h : R) (A B : Tri R) (s t : R)
theorem expansion :
    form h (mix s t A B) = s^3 * form h A + s^2*t * pol h A B +
      s*t^2 * pol h B A + t^3 * form h B := by
  simp only [form, sum, dual, pol, dot, grad, coeff, mix]
  ring

theorem polar :
    pol h (mix s t A B) A = 3*s^2 * form h A + 2*s*t * pol h A B + t^2 * pol h B A := by
  simp only [form, sum, dual, pol, dot, grad, coeff, mix]
  ring

theorem taut : pol h A A = 3*form h A := by
  simp only [form, sum, dual, pol, dot, grad, coeff]; ring

theorem linear : pol h A (mix s t A B) = s * pol h A A + t * pol h A B := by
  simp only [pol,dot,mix]; ring

theorem on_plane (ha : form h A=0) (hb : form h B=0) : form h (turn h A B)=0 := by
  rw [turn, expansion,ha,hb]; ring

theorem left_pol (ha : form h A=0) : pol h A (turn h A B) = -(pol h A B)^2 := by
  rw [turn,linear,taut,ha]; ring

theorem right_pol (ha : form h A=0) : pol h (turn h A B) A = -(pol h A B)^2 * pol h B A := by
  rw [turn,polar,ha]; ring

theorem back (ha : form h A = 0) : turn h A (turn h A B) = scale (-(pol h A B)^3) B := by
  change mix (pol h (turn h A B) A) (-(pol h A (turn h A B))) A (turn h A B) = _
  rw [left_pol h A B ha, right_pol h A B ha]
  apply Prod.ext
  · simp only [scale,turn,mix];ring
  · apply Prod.ext <;> simp only [scale,turn,mix] <;> ring

theorem rotate_form : form h (rot A) = form h A := by
  simp only [form, sum, dual, rot];ring

theorem rotate_pol : pol h (rot A) (rot B) = pol h A B := by
  simp only [pol,dot,grad,rot];ring

theorem rotate_grad : grad h (rot A) = rot (grad h A) := rfl

def det (A : Tri R) := A.1^3+A.2.1^3+A.2.2^3-3*A.1*A.2.1*A.2.2
def weight (A : Tri R) := A.1^2 - A.2.1*A.2.2

theorem det_expanded :
    2*det A = sum A*((A.1-A.2.1)^2+(A.2.1-A.2.2)^2+(A.2.2-A.1)^2) := by
  unfold det sum;ring

section
variable [IsDomain R]

theorem spanned (hd : det A ≠ 0) (h₁ : dot B A = 0)
    (h₂ : dot B (rot A) = 0) (h₃ : dot B (rot (rot A)) = 0) : B = 0 := by
  have e₁ : det A * B.1 = weight A * dot B A + weight (rot A) * dot B (rot A) +
      weight (rot (rot A)) * dot B (rot (rot A)) := by simp only [det,weight,dot,rot]; ring
  have e₂ : det A * B.2.1 = weight (rot A) * dot B A + weight (rot (rot A)) * dot B (rot A) +
      weight A * dot B (rot (rot A)) := by simp only [det,weight,dot,rot]; ring
  have e₃ : det A * B.2.2 = weight (rot (rot A)) * dot B A + weight A * dot B (rot A) +
      weight (rot A) * dot B (rot (rot A)) := by simp only [det,weight,dot,rot]; ring
  simp only [h₁,h₂,h₃,mul_zero,add_zero] at e₁ e₂ e₃
  exact Prod.ext ((mul_eq_zero.mp e₁).resolve_left hd)
    (Prod.ext ((mul_eq_zero.mp e₂).resolve_left hd) ((mul_eq_zero.mp e₃).resolve_left hd))

theorem twin (x z : R) (h₀ : h ≠ 0) (h₁ : h ≠ 1) (h₉ : h ≠ 9)
    (hf : form h (x,x,z) = 0) (hg : grad h (x,x,z) = 0) : x = 0 ∧ z = 0 := by
  by_cases he : z=x
  · subst z
    have zero : (h-9)*x^3 = 0 := by
      calc
        _ = -form h (x,x,x) := by simp only [form,sum,dual];ring
        _ = 0 := by rw [hf,neg_zero]
    have hx := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp
      ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr h₉))
    exact ⟨hx,hx⟩
  have hA : coeff h x x z = 0 := congrArg Prod.fst hg
  have hB : coeff h z x x = 0 := congrArg (fun t : Tri R => t.2.2) hg
  have id : (z-x)*(x+x+z-h*x)=coeff h x x z-coeff h z x x := by unfold coeff;ring
  rw [hA,hB,sub_self] at id
  have heq := (mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr he)
  have hz : z = h*x-2*x := by linear_combination heq
  have zero : h*(h-1)*x^3 = 0 := by
    rw [hz] at hf
    calc
      _ = form h (x,x,h*x-2*x) := by simp only [form,sum,dual];ring
      _ = 0 := hf
  have hx := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp
    ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)))
  exact ⟨hx, by rw [hz,hx,mul_zero,mul_zero,sub_zero]⟩

theorem smooth (h₀ : h ≠ 0) (h₁ : h ≠ 1) (h₉ : h ≠ 9)
    (hf : form h A = 0) (ha : A ≠ 0) : grad h A ≠ 0 := by
  intro hg
  have k : ∀ T : Tri R, form h T = 0 → grad h T = 0 → T.1 = T.2.1 → T = 0 := by
    rintro ⟨x,y,z⟩ hu hv (e : x=y)
    subst y
    obtain ⟨hx,hz⟩ := twin h x z h₀ h₁ h₉ hu hv
    rw [hx,hz]
    rfl
  rcases A with ⟨x,y,z⟩
  by_cases ex : x=y
  · exact ha (k (x,y,z) hf hg ex)
  have hr : form h (y,z,x) = 0 := (rotate_form h (x,y,z)).trans hf
  have hr' : grad h (y,z,x) = 0 := by
    change grad h (rot (x,y,z)) = 0
    rw [rotate_grad, hg];rfl
  by_cases ey : y=z
  · have hh := k (y,z,x) hr hr' ey
    have he := congrArg (fun t : Tri R => t.2.2) hh
    have he' := congrArg Prod.fst hh
    exact ex (he.trans he'.symm)
  have hA : coeff h x y z = 0 := congrArg Prod.fst hg
  have hB : coeff h y z x = 0 := congrArg (fun t : Tri R => t.2.1) hg
  have hC : coeff h z x y = 0 := congrArg (fun t : Tri R => t.2.2) hg
  have e : (x-y)*(x+y+z-h*z) = 0 := by unfold coeff at hA hB hC; linear_combination hB-hA
  have f : (y-z)*(x+y+z-h*x) = 0 := by unfold coeff at hA hB hC; linear_combination hC-hB
  have e' := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ex)
  have f' := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr ey)
  have ez : h*(z-x)=0 := by linear_combination f'-e'
  have ez' := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left h₀)
  have h2 : form h (z,x,y) = 0 := (rotate_form h (y,z,x)).trans hr
  have h2' : grad h (z,x,y) = 0 := by
    change grad h (rot (y,z,x)) = 0
    rw [rotate_grad,hr'];rfl
  have hh := k (z,x,y) h2 h2' ez'
  have he := congrArg (fun t : Tri R => t.2.1) hh
  have he' := congrArg (fun t : Tri R => t.2.2) hh
  exact ex (he.trans he'.symm)

theorem choose (h₀ : h ≠ 0) (h₁ : h ≠ 1) (h₉ : h ≠ 9) (hf : form h A = 0)
    (ha : A ≠ 0) (hd : det B ≠ 0) :
    pol h A B ≠ 0 ∨ pol h A (rot B) ≠ 0 ∨ pol h A (rot (rot B)) ≠ 0 := by
  by_contra! bad
  exact smooth h A h₀ h₁ h₉ hf ha
    (spanned B (grad h A) hd bad.1 bad.2.1 bad.2.2)

end
#print axioms expansion
#print axioms on_plane
#print axioms left_pol
#print axioms back
#print axioms smooth
#print axioms choose
#print axioms det_expanded
end
end DotsLift.Chord