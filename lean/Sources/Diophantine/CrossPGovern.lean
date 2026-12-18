import AstraTameCup

/-! Central bit for the *same* quadratically twisted four-lift in all
three remaining cosets.  No assumption on positive rank is made. -/
noncomputable section
namespace DotsLift.CrossPrime.Govern
open AstraSelmer DotsCurve.Tower AstraTame Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Mark := Quad ℚ × Quad ℚ
abbrev Two := Scalar × Scalar

def code (a : Mark) (g : G) : Two := (bits a.1 g,bits a.2 g)
def br (x y : Two) : Scalar := x.1*y.2+x.2*y.1
def plane (a c : Mark) : Function2 := fun g j => br (code c g) (code a j)

theorem twice (x : Scalar) : x+x=0 := by
  rw [←two_mul,show (2:Scalar)=0 by decide,zero_mul]

theorem br_swap (x y : Two) : br x y=br y x := by unfold br;ring

theorem br_self (x : Two) : br x x=0 := by
  unfold br
  rw [mul_comm x.2,twice]

theorem br_left (x y z : Two) : br (x+y) z=br x z+br y z := by
  simp only [br,Prod.fst_add,Prod.snd_add]
  ring

theorem br_right (x y z : Two) : br x (y+z)=br x y+br x z := by
  rw [br_swap,br_left,br_swap y,br_swap z]

theorem code_loc (a : Mark) : Loc (code a) := by
  intro g
  filter_upwards [(bits_char a.1).1 g,(bits_char a.2).1 g] with j h k
  simp only [code,h,k]

theorem code_mul (a : Mark) (g j : G) : code a (g*j)=code a g+code a j :=
  Prod.ext ((bits_char a.1).2 g (by simp) j (by simp))
    ((bits_char a.2).2 g (by simp) j (by simp))

theorem code_one (a : Mark) : code a 1=0 :=
  Prod.ext (bits_char a.1).one (bits_char a.2).one

theorem code_inv (a : Mark) (g : G) : code a g⁻¹= -code a g := by
  apply eq_neg_of_add_eq_zero_left
  rw [←code_mul,inv_mul_cancel,code_one]

theorem central_code (a : Mark) (g j : G) : code a (g*j*g⁻¹)=code a j := by
  rw [code_mul,code_mul,code_inv]
  abel

theorem bit_mul (x y : Quad ℚ) (g : G) : bits (x*y) g=bits x g+bits y g := by
  rcases Int.units_eq_one_or (x g) with hx|hx <;>
    rcases Int.units_eq_one_or (y g) with hy|hy <;>
    change (if x g*y g=1 then (0:Scalar) else 1)=_ <;>
    simp only [bits,hx,hy] <;> decide

theorem mul_code (a c : Mark) (g : G) : code (a*c) g=code a g+code c g :=
  Prod.ext (bit_mul a.1 c.1 g) (bit_mul a.2 c.2 g)

structure Governs (a c : Mark) (h : G → Scalar) : Prop where
  lc : Loc h
  law : ∀ g j : G, h g+h j-h (g*j)=plane a c g j

variable {a c : Mark} {h : G → Scalar}

theorem governs_of_split (hp : SplitOn ⊤ (plane a c)) : ∃ H, Governs a c H := by
  obtain ⟨H,hH,hx⟩ := hp
  exact ⟨H,hH,fun g j => (hx g (by simp) j (by simp)).symm⟩

theorem Governs.prod (hh : Governs a c h) (g j : G) :
    h (g*j) = h g+h j-plane a c g j := by
  linear_combination -(hh.law g j)

theorem Governs.one (hh : Governs a c h) : h 1=0 := by
  have hu := hh.law 1 1
  simpa [plane,code_one,br] using hu

theorem Governs.conj (hh : Governs a c h) {g : G}
    (ha : code a g=0) (hc : code c g=0) (j : G) : h (j*g*j⁻¹)=h g := by
  have e := hh.prod j j⁻¹
  rw [mul_inv_cancel,hh.one] at e
  rw [hh.prod,hh.prod j g]
  simp only [plane,code_mul,ha,hc,add_zero,br,Prod.fst_zero,Prod.snd_zero,
    mul_zero,zero_add,sub_zero] at e ⊢
  linear_combination -e

def swap (a c : Mark) (h : G → Scalar) (g : G) := h g+br (code c g) (code a g)
def plus (a : Mark) (h : G → Scalar) (g : G) := h g+(code a g).1*(code a g).2

theorem Governs.swapped (hh : Governs a c h) : Governs c a (swap a c h) := by
  constructor
  · intro g
    filter_upwards [hh.lc g,code_loc a g,code_loc c g] with j u v w
    simp only [swap,u,v,w]
  intro g j
  simp only [swap,hh.prod,plane,code_mul,br_left,br_right]
  rw [br_swap (code a g) (code c j)]
  linear_combination -(twice (br (code c j) (code a g)))

theorem Governs.added (hh : Governs a c h) : Governs a (a*c) (plus a h) := by
  constructor
  · intro g
    filter_upwards [hh.lc g,code_loc a g] with j u v
    simp only [plus,u,v]
  intro g j
  simp only [plus,hh.prod,plane,code_mul,mul_code,Prod.fst_add,Prod.snd_add,br]
  have hh' := twice (br (code a g) (code a j))
  unfold br at hh'
  linear_combination -hh'

def Crossed (a c : Mark) : Prop :=
  ∃ g j : G, code a g=0 ∧ (code c g).1=1 ∧ code a j=(0,1)

theorem Governs.turn (hh : Governs a c h) (hp : Crossed a c) :
    ∃ g j : G, h (g*j*(j*g)⁻¹)=1 := by
  obtain ⟨g,j,hg,hc,hj⟩ := hp
  refine ⟨g,j,?_⟩
  let t := g*j*(j*g)⁻¹
  have hz : code c t=0 := by
    rw [show t=g*j*(j*g)⁻¹ from rfl,code_mul,code_inv,code_mul,code_mul]
    abel
  have hl := hh.law t (j*g)
  rw [show t*(j*g)=g*j by unfold t;group,hh.prod j g,hh.prod g j] at hl
  simp only [plane,hg,hc,hj,hz,br,Prod.fst_zero,Prod.snd_zero,
    zero_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero] at hl
  change h t=1
  linear_combination hl - twice 1

#print axioms governs_of_split
#print axioms Governs.swapped
#print axioms Governs.added
#print axioms Governs.turn
end DotsLift.CrossPrime.Govern