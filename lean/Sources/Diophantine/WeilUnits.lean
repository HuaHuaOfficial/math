import DotsWeilHeight

/- Red 212 / DotsWeilCluster: static source joined before first elaboration. -/
/-! An ordered cluster of roots a,a+d·l with the isolated root a+d.
All identities below are in the original Legendre coordinates; there
is no assumption that a square root of d lies in the ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}

structure Chart (m a d l:L) : Prop where
  scale:d≠0
  root:a*(a-1)*(a-m)=0
  sum:1+m=3*a+d*(1+l)
  cross:m=3*a^2+2*a*d*(1+l)+d^2*l

def rawX : Points m→L
  | .zero => 0
  | .some x _ _ => x

def rawY : Points m→L
  | .zero => 0
  | .some _ y _ => y

def projected (a d:L) (P:Points m) := (rawX P-a)/d

theorem Chart.factor (h:Chart m a d l) (u:L) :
    (a+d*u)*(a+d*u-1)*(a+d*u-m)=d^3*node l u:=by
  unfold node
  linear_combination h.root-(2*a*d*u+d^2*u^2)*h.sum+d*u*h.cross

theorem Chart.tangent (h:Chart m a d l) (u:L) :
    3*(a+d*u)^2+2*(-(1+m))*(a+d*u)+m=d^2*(3*u^2-2*(1+l)*u+l):=by
  linear_combination -2*(a+d*u)*h.sum+h.cross

theorem Chart.undo (h:Chart m a d l) (P:Points m) :
    rawX P=a+d*projected a d P:=by
  unfold projected
  rw [mul_comm d,div_mul_cancel₀ _ h.scale]
  ring

theorem Chart.original (h:Chart m a d l) {P:Points m} (hn:P≠0) :
    rawY P^2=d^3*node l (projected a d P):=by
  have he:rawY P^2=rawX P*(rawX P-1)*(rawX P-m):=by
    cases P with
    | zero => exact (hn rfl).elim
    | some x y hxy => exact equation.mp hxy.1
  rw [he,←h.factor (projected a d P),←h.undo P]

theorem Chart.root_one (h:Chart m a d l) :
    (a+d)*(a+d-1)*(a+d-m)=0:=by simpa [node] using h.factor 1

theorem Chart.root_l (h:Chart m a d l) :
    (a+d*l)*(a+d*l-1)*(a+d*l-m)=0:=by simpa [node] using h.factor l

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.factor
#print axioms DotsWeil.FixedOdd.Node.Chart.original
end

/- Red 213 / DotsWeilDuplicate: static source joined before first elaboration. -/
/-! Project the actual group doubling into normalized x-coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}

theorem tangent_identity (l u:L) :
    (u^2-l)^2=(3*u^2-2*(1+l)*u+l)^2-4*(2*u-(1+l))*node l u:=by
  unfold node
  ring

theorem Chart.duplicate (h:Chart m a d l) {P:Points m} (hn:P+P≠0) :
    doubles l (projected a d P) (projected a d (P+P)):=by
  have hp:P≠0:=by intro he;rw [he,add_zero] at hn;exact hn rfl
  have he:=h.original hp
  let u:=projected a d P
  let z:=projected a d (P+P)
  obtain ⟨s,hs,hz⟩ : ∃s:L,s*(2*rawY P)=d^2*(3*u^2-2*(1+l)*u+l) ∧
      d*(z+2*u-(1+l))=s^2:=by
    unfold u z
    cases P with
    | zero=>exact (hp rfl).elim
    | some x y hxy=>
      have hy:y≠(E m).negY x y:=by
        intro hy
        apply hn
        exact Affine.Point.add_self_of_Y_eq hy
      have hx:=h.undo (Affine.Point.some x y hxy)
      change x=a+d*projected a d (Affine.Point.some x y hxy) at hx
      let s:=(E m).slope x x y y
      refine ⟨s,?_,?_⟩
      · change s*(2*y)=_
        have hs:(E m).slope x x y y*(y-(E m).negY x y)=
            3*x^2+2*(-(1+m))*x+m:=by
          rw [Affine.slope_of_Y_ne rfl hy,div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
          change 3*x^2+2*(-(1+m))*x+m-0*y=_
          rw [zero_mul,sub_zero]
        rw [neg_y,show y- -y=2*y by ring] at hs
        exact hs.trans (by rw [←h.tangent,←hx])
      · have hz:=h.undo ((Affine.Point.some x y hxy)+(Affine.Point.some x y hxy))
        rw [Affine.Point.add_self_of_Y_ne hy] at hz ⊢
        change s^2+0*s-(-(1+m))-x-x=a+d*_ at hz
        linear_combination -hz-2*hx+h.sum
  change rawY P^2=d^3*node l u at he
  change (u^2-l)^2=4*z*node l u
  apply mul_left_cancel₀ (pow_ne_zero 4 h.scale)
  calc
    d^4*(u^2-l)^2=(d^2*(3*u^2-2*(1+l)*u+l))^2-
        4*d*(2*u-(1+l))*(d^3*node l u):=by rw [tangent_identity];ring
    _=4*(s^2-d*(2*u-(1+l)))*rawY P^2:=by rw [←hs,←he];ring
    _=_:=by rw [←hz,he];ring

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.duplicate
end

/- Red 214 / DotsWeilUnits: static source joined before first elaboration. -/
/-! Translation by the clustered two-torsion point exchanges the two
inverse images of the unit locus. This constructs the wanted half on
the true Legendre curve, with no local square root built into the axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}


def root (hm:m≠0) (hl:m≠1) (ha:a*(a-1)*(a-m)=0) : Points m :=
  Affine.Point.some a 0 ((smooth hm hl).mpr (by rw [ha,zero_pow (by decide : (2:ℕ)≠0)]))

theorem root_twice (hm:m≠0) (hl:m≠1) (ha:a*(a-1)*(a-m)=0) :
    root hm hl ha+root hm hl ha=0:=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem Chart.translate (h:Chart m a d l) (hm:m≠0) (hl:m≠1)
    {P:Points m} (hp:P≠0) (hu:projected a d P≠0) :
    projected a d (P+_root_.DotsWeil.FixedOdd.Node.root hm hl h.root)*projected a d P=l:=by
  have he:=h.original hp
  let u:=projected a d P
  let z:=projected a d (P+_root_.DotsWeil.FixedOdd.Node.root hm hl h.root)
  obtain ⟨s,hs,hz⟩ : ∃s:L,s*(d*u)=rawY P ∧ d*(z+u-(1+l))=s^2:=by
    unfold u z
    cases P with
    | zero=>exact (hp rfl).elim
    | some x y hxy=>
      have hx:=h.undo (Affine.Point.some x y hxy)
      change x=a+d*projected a d (Affine.Point.some x y hxy) at hx
      have hn:x≠a:=by
        intro hh
        apply hu
        change (x-a)/d=0
        rw [hh,sub_self,zero_div]
      let s:=(E m).slope x a y 0
      refine ⟨s,?_,?_⟩
      · rw [show d*projected a d (Affine.Point.some x y hxy)=x-a by linear_combination -hx]
        unfold s
        rw [Affine.slope_of_X_ne hn,div_mul_cancel₀ _ (sub_ne_zero.mpr hn),sub_zero] <;> rfl
      · have hz:=h.undo (Affine.Point.some x y hxy+_root_.DotsWeil.FixedOdd.Node.root hm hl h.root)
        unfold _root_.DotsWeil.FixedOdd.Node.root at hz ⊢
        rw [Affine.Point.add_of_X_ne hn] at hz ⊢
        change s^2+0*s-(-(1+m))-x-a=a+d*_ at hz
        linear_combination -hz-hx+h.sum
  change rawY P^2=d^3*node l u at he
  change z*u=l
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 h.scale) hu)
  rw [←hs,mul_pow,←hz] at he
  unfold node at he
  linear_combination he

variable [IsUltrametricDist L]
theorem Chart.choose_half (h:Chart m a d l) (hm:m≠0) (hl:m≠1)
    (h₀:0<‖l‖) (h₁:‖l‖<1) (h₄:‖(4:L)‖=1)
    {P Q:Points m} (hp:P≠0) (hu:‖projected a d P‖=1) (hq:Q+Q=P) :
    ∃T:Points m,T+T=P ∧ ‖projected a d T‖=1:=by
  have hn:Q+Q≠0:=by rw [hq];exact hp
  have hw:=h.duplicate hn
  rw [hq] at hw
  rcases hw.preunit h₄ h₀ h₁ hu with hh|hh
  · exact ⟨Q,hq,hh⟩
  have hv:=h.translate hm hl (P:=Q)
    (by intro hz;rw [hz,add_zero] at hn;exact hn rfl)
    (norm_pos_iff.mp (h₀.trans_eq hh.symm))
  refine ⟨Q+_root_.DotsWeil.FixedOdd.Node.root hm hl h.root,?_,?_⟩
  · rw [add_add_add_comm,hq,root_twice,add_zero]
  have hx:=congrArg norm hv
  rw [norm_mul,hh] at hx
  exact mul_right_cancel₀ h₀.ne' (hx.trans (one_mul _).symm)

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.translate
#print axioms DotsWeil.FixedOdd.Node.Chart.choose_half
end
