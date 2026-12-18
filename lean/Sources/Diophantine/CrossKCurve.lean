import AstraCoboundary

/-! Full split three-root model, with neither root normalized by a nonsquare.
    The actual group law is Mathlib's.  The sign convention agrees with the
    radial characters in AstraSelmer.  Pole values use the two derivatives. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open WeierstrassCurve
open AstraSelmer (radial radial_sq)
open DotsCurve (adjusted)
variable {k : Type} [Field k] {α β x y : k}

def E (α β : k) : Affine k := ⟨0, -(α+β), 0, α*β, 0⟩
abbrev Points (α β : k) := (E α β).Point

theorem discriminant (α β : k) : (E α β).Δ = 16*α^2*β^2*(α-β)^2 := by
  simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem delta_ne [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    (E α β).Δ ≠ 0 := by
  rw [discriminant]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    (pow_ne_zero _ hb)) (pow_ne_zero _ (sub_ne_zero.mpr hab))

theorem elliptic [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    (E α β).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (delta_ne ha hb hab)⟩

theorem equation : (E α β).Equation x y ↔ y^2 = x*(x-α)*(x-β) := by
  rw [Affine.equation_iff]
  simp only [E, zero_mul, add_zero]
  ring_nf

theorem smooth [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    (E α β).Nonsingular x y ↔ y^2 = x*(x-α)*(x-β) :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (delta_ne ha hb hab)).symm.trans equation

@[simp] theorem neg_y (α β x y : k) : (E α β).negY x y = -y := by simp [Affine.negY,E]

section Bits
variable [DecidableEq k]

def pair : Points α β → k × k
  | .zero => (1,1)
  | .some x _ _ => (adjusted (α*β) x, adjusted (α*(α-β)) (x-α))

@[simp] theorem pair_zero (α β : k) : pair (0 : Points α β)=(1,1) := rfl
@[simp] theorem pair_some (h : (E α β).Nonsingular x y) :
    pair (.some x y h)=(adjusted (α*β) x, adjusted (α*(α-β)) (x-α)) := rfl

theorem pair_ne (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) (P : Points α β) :
    (pair P).1 ≠ 0 ∧ (pair P).2 ≠ 0 := by
  cases P with
  | zero => exact ⟨one_ne_zero,one_ne_zero⟩
  | some x y h =>
    have h1 := mul_ne_zero ha hb
    have h2 := mul_ne_zero ha (sub_ne_zero.mpr hab)
    simp only [pair_some,adjusted]
    constructor <;> split <;> assumption

def Represents (P : Points α β) (a b : k) : Prop :=
  IsSquare ((pair P).1/a) ∧ IsSquare ((pair P).2/b)

def roots : Points α β → k × k
  | .zero => (1,1)
  | .some x y _ => (radial (α*β) x y, radial (α*(α-β)) (x-α) y)

@[simp] theorem roots_zero : roots (0 : Points α β) = (1,1) := rfl
@[simp] theorem roots_some (h : (E α β).Nonsingular x y) :
    roots (.some x y h) = (radial (α*β) x y, radial (α*(α-β)) (x-α) y) := rfl

variable [CharZero k]

theorem roots_sq (R : Points α β) :
    (roots R).1 ^ 2 = (pair (R+R)).1 ∧ (roots R).2 ^ 2 = (pair (R+R)).2 := by
  cases R with
  | zero =>
    change (1:k)^2=1 ∧ (1:k)^2=1
    simp
  | some x y h =>
    by_cases hy : y=0
    · have he : y = (E α β).negY x y := by rw [hy,neg_y,neg_zero]
      rw [Affine.Point.add_self_of_Y_eq he,pair_zero,roots_some]
      simp [radial,hy]
    have he : y ≠ (E α β).negY x y := by
      rw [neg_y]
      exact fun hzero => hy (by linear_combination hzero/2)
    have hx : (E α β).addX x x ((E α β).slope x x y y) = (x^2-α*β)^2/(2*y)^2 := by
      rw [Affine.addX_self_of_Y_ne h.1 he,Affine.den_duplication_eq h.1]
      simp only [E,b₄,b₆,b₈]
      ring
    have hx1 : (E α β).addX x x ((E α β).slope x x y y)-α =
        ((x-α)^2-(α*(α-β)))^2/(2*y)^2 := by
      rw [hx]
      field_simp
      linear_combination -4*α*(equation.mp h.1)
    rw [Affine.Point.add_self_of_Y_ne he,pair_some,roots_some]
    constructor
    · change radial (α*β) x y ^ 2 = adjusted (α*β) _
      rw [hx,radial_sq hy]
    · change radial (α*(α-β)) (x-α) y ^ 2 = adjusted (α*(α-β)) _
      rw [hx1,radial_sq hy]

theorem roots_ne (ha : α≠0) (hb : β≠0) (hab : α≠β) (R : Points α β) :
    (roots R).1 ≠ 0 ∧ (roots R).2 ≠ 0 := by
  obtain ⟨h1,h2⟩ := roots_sq R
  obtain ⟨n1,n2⟩ := pair_ne ha hb hab (R+R)
  exact ⟨fun h => n1 (by rw [←h1,h];ring),fun h => n2 (by rw [←h2,h];ring)⟩

variable {r s t : k}

theorem half_formula (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (h : (E α β).Nonsingular x y)
    (hr : r^2=x) (hs : s^2=x-α) (ht : t^2=x-β) (he : r*s*t= -y) :
    ∃ P : Points α β, P+P = .some x y h := by
  have h₁ : r+s≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hr
    exact ha (by linear_combination hs - hr)
  have h₂ : r+t≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hr
    exact hb (by linear_combination ht - hr)
  have h₃ : s+t≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hs
    exact hab.symm (by linear_combination ht - hs)
  let X := x+r*s+s*t+r*t
  let Y := -((r+s)*(r+t)*(s+t))
  let l := -(r+s+t)
  have hx : X=(r+s)*(r+t) := by unfold X;linear_combination -hr
  have hx1 : X-α=(r+s)*(s+t) := by unfold X;linear_combination -hs
  have hxm : X-β=(r+t)*(s+t) := by unfold X;linear_combination -ht
  have hY : Y≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  have hP : (E α β).Nonsingular X Y := by
    rw [smooth ha hb hab,hx1,hxm,hx]
    unfold Y
    ring
  have hn : Y≠(E α β).negY X Y := by
    rw [neg_y]
    exact fun e => hY (by linear_combination e/2)
  have hl' : (E α β).slope X X Y Y=l := by
    rw [Affine.slope_of_Y_ne rfl hn,div_eq_iff (sub_ne_zero.mpr hn),neg_y]
    change 3*X^2+2*(-(α+β))*X+α*β-0*Y=l*(Y- -Y)
    rw [show 3*X^2+2*(-(α+β))*X+α*β-0*Y=
        X*(X-α)+X*(X-β)+(X-α)*(X-β) by ring,hx1,hxm,hx]
    unfold l Y
    ring
  have hX : (E α β).addX X X l=x := by
    change l^2+0*l-(-(α+β))-X-X=x
    unfold l X
    linear_combination hr+hs+ht
  have hY' : (E α β).addY X X Y l=y := by
    rw [Affine.addY,neg_y,Affine.negAddY,hX]
    unfold l X Y
    linear_combination -he
  refine ⟨.some X Y hP,?_⟩
  rw [Affine.Point.add_self_of_Y_ne hn,Affine.Point.some.injEq,hl']
  exact ⟨hX,hY'⟩

theorem halve [IsAlgClosed k] (ha : α≠0) (hb : β≠0) (hab : α≠β) (P : Points α β) :
    ∃ Q : Points α β, Q+Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0<2 by decide)
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (x-α) (show 0<2 by decide)
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x-β) (show 0<2 by decide)
    have he : (r*s*t)^2=y^2 := by rw [mul_pow,mul_pow,hr,hs,ht,equation.mp h.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
    · exact half_formula ha hb hab h (show (-r)^2=x by rw [neg_sq,hr]) hs ht
        (by rw [neg_mul,neg_mul,h'])
    exact half_formula ha hb hab h hr hs ht h'

end Bits
section Tor
variable [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

def T₀ : Points α β := .some 0 0 ((smooth ha hb hab).mpr (by ring))
def Ta : Points α β := .some α 0 ((smooth ha hb hab).mpr (by ring))
def Tb : Points α β := .some β 0 ((smooth ha hb hab).mpr (by ring))

variable [DecidableEq k]

theorem t0_double : T₀ ha hb hab + T₀ ha hb hab = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
theorem t1_double : Ta ha hb hab + Ta ha hb hab = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
theorem tm_double : Tb ha hb hab + Tb ha hb hab = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem t01 : T₀ ha hb hab + Ta ha hb hab = Tb ha hb hab := by
  rw [T₀,Ta,Tb,Affine.Point.add_of_X_ne ha.symm,Affine.Point.some.injEq,
    Affine.slope_of_X_ne ha.symm]
  simp [Affine.addY,Affine.negAddY,Affine.addX,E] <;> ring

theorem t10 : Ta ha hb hab + T₀ ha hb hab = Tb ha hb hab := by rw [add_comm,t01]

def bitPoint (P : Points α β) (u : ℤˣ) : Points α β := if u=1 then 0 else P
def torsion (u v : ℤˣ) : Points α β :=
  bitPoint (Ta ha hb hab) u + bitPoint (T₀ ha hb hab) v

@[simp] theorem tor11 : torsion ha hb hab 1 1 = 0 := by simp [torsion,bitPoint]
@[simp] theorem tor1n : torsion ha hb hab 1 (-1) = T₀ ha hb hab := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide]
@[simp] theorem torn1 : torsion ha hb hab (-1) 1 = Ta ha hb hab := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide]
@[simp] theorem tornn : torsion ha hb hab (-1) (-1) = Tb ha hb hab := by
  simp [torsion,bitPoint,show (-1:ℤˣ) ≠ 1 by decide,t10]

omit [CharZero k] in
private theorem bitPoint_mul (P : Points α β) (hp : P+P=0) (u v : ℤˣ) :
    bitPoint P (u*v) = bitPoint P u + bitPoint P v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [bitPoint,show (-1:ℤˣ) ≠ 1 by decide,hp]

theorem torsion_mul (u v a b : ℤˣ) :
    torsion ha hb hab (u*a) (v*b) = torsion ha hb hab u v + torsion ha hb hab a b := by
  unfold torsion
  rw [bitPoint_mul _ (t1_double ha hb hab),bitPoint_mul _ (t0_double ha hb hab)]
  abel

theorem torsion_double (u v : ℤˣ) : torsion ha hb hab u v + torsion ha hb hab u v = 0 := by
  rw [←torsion_mul,Int.units_mul_self,Int.units_mul_self,tor11]

theorem torsion_eq_zero {u v : ℤˣ} : torsion ha hb hab u v = 0 ↔ u=1 ∧ v=1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [T₀,Ta,Tb,Affine.Point.some_ne_zero,show (-1:ℤˣ) ≠ 1 by decide]

theorem torsion_injective {u v a b : ℤˣ} (h : torsion ha hb hab u v = torsion ha hb hab a b) :
    u=a ∧ v=b := by
  have hx : torsion ha hb hab (u*a) (v*b) = 0 := by rw [torsion_mul,h,torsion_double]
  obtain ⟨hu,hv⟩ := (torsion_eq_zero ha hb hab).mp hx
  exact ⟨mul_right_cancel (hu.trans (Int.units_mul_self a).symm),
    mul_right_cancel (hv.trans (Int.units_mul_self b).symm)⟩

theorem nonsingular_y_zero {x y : k} (h : (E α β).Nonsingular x y)
    (he : (Affine.Point.some x y h) + (Affine.Point.some x y h) = 0) : y=0 := by
  by_cases hy : y=(E α β).negY x y
  · rw [neg_y] at hy
    linear_combination hy/2
  rw [Affine.Point.add_self_of_Y_ne hy] at he
  exact (Affine.Point.some_ne_zero _ he).elim

theorem torsion_surjective (P : Points α β) (hp : P+P=0) :
    ∃ u v : ℤˣ, torsion ha hb hab u v = P := by
  cases P with
  | zero => exact ⟨1,1,tor11 ha hb hab⟩
  | some x y h =>
    have hy := nonsingular_y_zero h hp
    subst y
    have hx : x=0 ∨ x=α ∨ x=β := by
      simpa [mul_eq_zero,or_assoc,sub_eq_zero] using (equation.mp h.1).symm
    rcases hx with rfl | rfl | rfl
    · exact ⟨1,-1,tor1n ha hb hab⟩
    · exact ⟨-1,1,torn1 ha hb hab⟩
    · exact ⟨-1,-1,tornn ha hb hab⟩

def torsionEquiv : (ℤˣ × ℤˣ) ≃ {P : Points α β // P+P=0} :=
  Equiv.ofBijective (fun z => ⟨torsion ha hb hab z.1 z.2,torsion_double ha hb hab z.1 z.2⟩)
    ⟨fun x y h => Prod.ext (torsion_injective ha hb hab (congrArg Subtype.val h)).1
      (torsion_injective ha hb hab (congrArg Subtype.val h)).2,
     fun P => by
       obtain ⟨u,v,he⟩ := torsion_surjective ha hb hab P.val P.property
       exact ⟨(u,v),Subtype.ext he⟩⟩

include ha hb hab in
theorem torsion_card : Nat.card {P : Points α β // P+P=0} = 4 := by
  rw [←Nat.card_congr (torsionEquiv ha hb hab)]
  have hu : Nat.card ℤˣ = 2 := by
    let f : Bool → ℤˣ := fun t => if t then 1 else -1
    have hf : Function.Bijective f := by
      constructor
      · intro a b e
        cases a <;> cases b <;> simp [f,show (-1:ℤˣ) ≠ 1 by decide,show (1:ℤˣ) ≠ -1 by decide] at e ⊢
      · intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
    rw [←Nat.card_eq_of_bijective f hf]
    simp
  rw [Nat.card_prod,hu]

end Tor
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.elliptic
#print axioms DotsLift.CrossPrime.Triad.roots_sq
#print axioms DotsLift.CrossPrime.Triad.halve
#print axioms DotsLift.CrossPrime.Triad.torsion_card
