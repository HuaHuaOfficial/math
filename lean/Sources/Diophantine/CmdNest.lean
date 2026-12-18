import DotsCmdRay
import DotsWeilUnits
import AstraTateAxes
import AstraTorsion
import DotsWeilFull
import DotsPulseGenerator
import DotsWeilGoodWall

/-! Ordered local assembly for the fixed-prime readout; adapted from DotsWeilPerch, DotsWeilAxisSign, DotsWeilJointRoot, DotsWeilTangentSign. -/

/- Red 215 / DotsWeilSlot: static source joined before first elaboration. -/
/-! Factoring through x + l/x avoids a derivative, a regular-model
assumption, and any choice of sign of the square root of the scale.
The two intermediate roots merge exactly at the isolated branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}

variable {x z : L}

def slot (l x:L) := x+l/x

theorem doubles.square (h:doubles l x z) (hx:x≠0) :
    (slot l x-2*z)^2=4*(z-1)*(z-l):=by
  unfold doubles node at h
  unfold slot
  field_simp
  linear_combination h

theorem doubles.special (h:doubles l x 1) (hx:x≠0) : slot l x=2:=by
  have he:=h.square hx
  rw [sub_self,mul_zero,zero_mul,sq_eq_zero_iff,sub_eq_zero,mul_one] at he
  exact he

theorem doubles.transverse (h:doubles l x 1) (hx:x≠0) :
    node l x=(x*(x-1))^2:=by
  have hu:=h.special hx
  unfold slot at hu
  field_simp at hu
  unfold node
  linear_combination -(x*(x-1))*hu

variable [IsUltrametricDist L]

theorem slot_inj {y:L} (hl:‖l‖<1) (hx:‖x‖=1) (hy:‖y‖=1)
    (he:slot l x=slot l y) : x=y:=by
  have hx':x≠0:=norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hy':y≠0:=norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm)
  have hn:x*y≠l:=by
    intro hv
    rw [←hv,norm_mul,hx,hy,one_mul] at hl
    exact lt_irrefl _ hl
  unfold slot at he
  field_simp at he
  have hv:(x-y)*(x*y-l)=0:=by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr hn))

theorem doubles.special_unique {y:L} (hl:‖l‖<1) (hx:‖x‖=1) (hy:‖y‖=1)
    (h:doubles l x 1) (g:doubles l y 1) : x=y:=
  slot_inj hl hx hy ((h.special (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm))).trans
    (g.special (norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm))).symm)

theorem doubles.unique {y:L} (h₂:‖(2:L)‖=1) (h₄:‖(4:L)‖=1) (hl:‖l‖<1)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (hz':‖z-1‖=1) (hd:‖x-y‖<1)
    (h:doubles l x z) (g:doubles l y z) : x=y:=by
  have he:=h.square (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm))
  have he':=g.square (norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm))
  apply slot_inj hl hx hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans he'.symm) with hr|hr
  · linear_combination hr
  have hr':slot l x-slot l y=2*(slot l x-2*z):=by linear_combination -hr
  have hv:‖slot l x-slot l y‖<1:=by
    have h₁:‖slot l x-x‖<1:=by
      rw [slot,add_sub_cancel_left,norm_div,hx,div_one];exact hl
    have h₂':‖y-slot l y‖<1:=by
      rw [norm_sub_rev,slot,add_sub_cancel_left,norm_div,hy,div_one];exact hl
    exact bridge_lt h₁ (bridge_lt hd h₂')
  rw [hr',norm_mul,h₂,one_mul] at hv
  have hu:‖slot l x-2*z‖^2=1:=by
    rw [←norm_pow,he,norm_mul,norm_mul,h₄,hz',gap (hl.trans_eq hz.symm),hz,one_mul,one_mul]
  exact False.elim (hv.ne ((pow_left_inj₀ (norm_nonneg _) zero_le_one
    (by decide : (2:ℕ)≠0)).mp (hu.trans (one_pow _).symm)))

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.doubles.special_unique
#print axioms DotsWeil.FixedOdd.Node.doubles.unique
end

/- Red 216 / DotsWeilSelected: static source joined before first elaboration. -/
/-! The isolated and clustered roots give the actual complete two-frame,
and one compatible tower is selected with unit x at every positive step. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}

open G5.AstraTate G5.AstraShear AstraSelmer

theorem two_frame (hm:m≠0) (hl:m≠1) (half:∀P:Points m,∃Q,Q+Q=P)
    {P Q:Points m} (h₁:P+P=0) (h₂:Q+Q=0)
    (hp:P≠0) (hq:Q≠0) (hne:P≠Q) : Frame P Q:=by
  refine ⟨half,h₁,h₂,hp,hq,hne,?_⟩
  let T:={R:Points m//R+R=0}
  have ht:Nat.card T=4:=torsion_card hm hl
  let _ : Finite T:=Nat.finite_of_card_ne_zero (ht.trans_ne (by decide))
  let _ := Fintype.ofFinite T
  let A:T:=⟨P,h₁⟩
  let B:T:=⟨Q,h₂⟩
  let O:T:=⟨0,add_zero _⟩
  let C:T:=⟨P+Q,by rw [add_add_add_comm,h₁,h₂,add_zero]⟩
  have ha:A≠O:=fun h=>hp (congrArg Subtype.val h)
  have hb:B≠O:=fun h=>hq (congrArg Subtype.val h)
  have hab:A≠B:=fun h=>hne (congrArg Subtype.val h)
  have hc:C≠O:=by
    intro h
    have e:P+Q=0:=congrArg Subtype.val h
    exact hne (add_left_cancel (h₁.trans e.symm))
  have hca:C≠A:=by
    intro h
    have e:P+Q=P:=congrArg Subtype.val h
    exact hq (add_left_cancel (e.trans (add_zero P).symm))
  have hcb:C≠B:=by
    intro h
    have e:P+Q=Q:=congrArg Subtype.val h
    exact hp (add_right_cancel (e.trans (zero_add Q).symm))
  let S:Finset T:={C,A,B,O}
  have hs:S=Finset.univ:=by
    apply Finset.eq_univ_of_card
    rw [←Nat.card_eq_fintype_card,ht]
    simp [S,Finset.card_insert_of_notMem,ha,hb,hab,hc,hca,hcb]
  intro R hR
  have h: (⟨R,hR⟩:T)∈S:=by rw [hs];exact Finset.mem_univ _
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h|h
  · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  exact Or.inl (congrArg Subtype.val h)

variable [IsUltrametricDist L]

theorem Chart.axes (h:Chart m a d l) (hm:m≠0) (hl:m≠1)
    (half:∀P:Points m,∃Q,Q+Q=P) (h₀:0<‖l‖) (h₁:‖l‖<1) (h₄:‖(4:L)‖=1) :
    ∃U:Axes (Points m),projected a d (U.P.point 1)=1 ∧ projected a d (U.Q.point 1)=0 ∧
      ∀n:ℕ,‖projected a d (U.P.point (n+1))‖=1:=by
  let p:=_root_.DotsWeil.FixedOdd.Node.root hm hl h.root_one
  let q:=_root_.DotsWeil.FixedOdd.Node.root hm hl h.root
  have hp:projected a d p=1:=by
    change (a+d-a)/d=1
    rw [add_sub_cancel_left,div_self h.scale]
  have hq:projected a d q=0:=by
    change (a-a)/d=0
    rw [sub_self,zero_div]
  have fr:Frame p q:=two_frame hm hl half (root_twice _ _ _) (root_twice _ _ _)
    (Affine.Point.some_ne_zero _) (Affine.Point.some_ne_zero _)
    (by intro e;rw [e,hq] at hp;exact zero_ne_one hp)
  let V:={P:Points m//P≠0 ∧ ‖projected a d P‖=1}
  let u:V:=⟨p,fr.pn,by rw [hp,norm_one]⟩
  have lift (x:V) : ∃y:V,y.val+y.val=x.val:=by
    obtain ⟨T,hT⟩:=half x.val
    obtain ⟨W,hW,hW'⟩:=h.choose_half hm hl h₀ h₁ h₄ x.property.1 x.property.2 hT
    refine ⟨⟨W,?_,hW'⟩,hW⟩
    intro he
    rw [he,add_zero] at hW
    exact x.property.1 hW.symm
  choose s hs using lift
  let v:ℕ→Points m:=fun n=>(s^[n] u).val
  let y:ℕ→Points m:=fun n=>Nat.casesOn n 0 v
  have hh (n:ℕ) : y (n+1)+y (n+1)=y n:=by
    cases n with
    | zero=>exact fr.p2
    | succ n=>
      change (s^[n+1] u).val+(s^[n+1] u).val=(s^[n] u).val
      rw [Function.iterate_succ_apply',hs]
  let P:Tower (Points m):=⟨y,rfl,hh⟩
  obtain ⟨Q,hQ⟩:=construct fr.swap
  have hP:P.point 1=p:=rfl
  exact ⟨⟨P,Q,by rw [hP,hQ];exact fr⟩,hp,by change projected a d (Q.point 1)=0;rw [hQ,hq],
    fun n=>(s^[n] u).property.2⟩

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.two_frame
#print axioms DotsWeil.FixedOdd.Node.Chart.axes
end

/- Red 217 / DotsWeilPerch: static source joined before first elaboration. -/
/-! Apply the two radius calculations to the same pair of actual
coherent torsion axes, including the first nonzero dyadic level. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve
open scoped Classical
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L}

open G5.AstraTate

theorem top_ne {P:Tower (Points m)} (hp:P.point 1≠0) (n:ℕ) : P.point (n+1)≠0:=by
  intro h
  have ht:=top P n
  rw [h,smul_zero] at ht
  exact hp ht.symm

theorem Chart.progress (h:Chart m a d l) {P:Tower (Points m)} (hp:P.point 1≠0) (n:ℕ) :
    doubles l (projected a d (P.point (n+2))) (projected a d (P.point (n+1))):=by
  have hn:P.point (n+2)+P.point (n+2)≠0:=by rw [P.step];exact top_ne hp n
  simpa only [P.step] using h.duplicate hn

variable [IsUltrametricDist L]
theorem Chart.distinct (h:Chart m a d l) {P:Tower (Points m)} (hp:P.point 1≠0)
    (hl:‖l‖<1) (h₄:‖(4:L)‖=1)
    (hu:∀n:ℕ,‖projected a d (P.point (n+1))‖=1) (n:ℕ) :
    ‖projected a d (P.point (n+2))-1‖=1:=
  ((h.progress hp n).right_end h₄ hl (hu n).le (hu (n+1))).2

theorem Chart.transverse_size (h:Chart m a d l) {Q:Tower (Points m)} (hq:Q.point 1≠0)
    (hz:projected a d (Q.point 1)=0) (h₀:0<‖l‖) (hl:‖l‖<1) (h₄:‖(4:L)‖=1)
    {n k:ℕ} (hk:Odd k) {P:ℝ} (hp:0<P) (hv:‖l‖=P^(2^n*k:ℕ)) :
    ∃j:ℕ,Odd j ∧ ‖projected a d (Q.point (n+2))‖^2=P^j:=
  doubles.exact_half h₀ hl h₄ (fun n=>projected a d (Q.point (n+1))) hz
    (h.progress hq) hk hp hv

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.progress
#print axioms DotsWeil.FixedOdd.Node.Chart.distinct
#print axioms DotsWeil.FixedOdd.Node.Chart.transverse_size
end

/- Red 218 / DotsWeilSides: static source joined before first elaboration. -/
/-! Exact equivariance on the original geometric group. The sign of
the y-coordinate is first checked, not inferred from equality of x. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve AstraSelmer G5.AstraTate
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {a d l:PadicAlgCl p}
variable {P:Geom m} {U:Tower (Geom m)} {g:Γ ℚ_[p]} {s:ℤˣ}

theorem apply_raw (g:Γ ℚ_[p]) (P:Geom m) :
    rawX (act m g P)=g (rawX P) ∧ rawY (act m g P)=g (rawY P):=by
  cases P with
  | zero=>exact ⟨(map_zero g).symm,(map_zero g).symm⟩
  | some=>exact ⟨rfl,rfl⟩

theorem apply_projected (ha:g a=a) (hd:g d=d) (P:Geom m) :
    projected a d (act m g P)=g (projected a d P):=by
  rw [projected,projected,(apply_raw g P).1,map_div₀,map_sub,ha,hd]

theorem sides (hx:g (rawX P)=rawX P) :
    act m g P=P ∨ act m g P= -P:=by
  cases P with
  | zero=>exact Or.inl rfl
  | some x y h=>
    change g x=x at hx
    have he:(g y)^2=y^2:=by
      have hu:=equation.mp h.1
      rw [←map_pow,hu,map_mul,map_mul,map_sub,map_sub,map_one,g.commutes,hx]
    rw [act_some,Affine.Point.neg_some,Affine.Point.some.injEq,Affine.Point.some.injEq,neg_y]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr ⟨hx,h⟩

theorem from_sign (hx:g (rawX P)=rawX P)
    (hy:g (rawY P)=AstraSelmer.sign (PadicAlgCl p) s*rawY P) :
    act m g P=(s:ℤ) • P:=by
  cases P with
  | zero=>change act m g 0 = (s:ℤ) • (0:Geom m);rw [act_zero,smul_zero]
  | some x y h=>
    change g x=x at hx
    change g y=AstraSelmer.sign (PadicAlgCl p) s*y at hy
    rcases Int.units_eq_one_or s with rfl|rfl
    · rw [AstraSelmer.sign_one,one_mul] at hy
      rw [Units.val_one,one_smul,act_some,Affine.Point.some.injEq]
      exact ⟨hx,hy⟩
    · rw [AstraSelmer.sign_neg_one,neg_one_mul] at hy
      rw [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul,act_some,
        Affine.Point.neg_some,Affine.Point.some.injEq,neg_y]
      exact ⟨hx,hy⟩

theorem from_double (hx:g (rawX P)=rawX P) (hn:(P+P)+(P+P)≠0)
    (he:act m g (P+P)=(s:ℤ) • (P+P)) : act m g P=(s:ℤ) • P:=by
  rw [act_add] at he
  rcases Int.units_eq_one_or s with rfl|rfl
  · rw [Units.val_one,one_smul] at he ⊢
    rcases sides hx with h|h
    · exact h
    rw [h] at he
    have hv:P+P= -(P+P):=he.symm.trans (by abel)
    exact (hn ((congrArg (fun t=>t+(P+P)) hv).trans (neg_add_cancel _))).elim
  rw [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul] at he ⊢
  rcases sides hx with h|h
  · rw [h] at he
    exact (hn ((congrArg (fun t=>t+(P+P)) he).trans (neg_add_cancel _))).elim
  exact h

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.from_sign
#print axioms DotsWeil.FixedOdd.Node.from_double
end

/- Red 219 / DotsWeilQuarter: static source joined before first elaboration. -/
/-! The quarter-axis action is determined by the sign on a square root
of d.  Its proof works for either Frobenius or inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve AstraSelmer G5.AstraTate
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {a d l:PadicAlgCl p}
variable {P:Geom m} {U:Tower (Geom m)} {g:Γ ℚ_[p]} {s:ℤˣ}

theorem map_double (hd:doubles l (projected a d P) (1:PadicAlgCl p))
    (hl:g l=l) : doubles l (g (projected a d P)) 1:=by
  unfold doubles node at hd ⊢
  simpa only [map_sub,map_one,map_mul,map_ofNat,map_pow,hl] using congrArg g hd

theorem Chart.raw_fixed (h:Chart (ι ℚ_[p] m) a d l)
    (ha:g a=a) (hd:g d=d) (hx:g (projected a d P)=projected a d P) :
    g (rawX P)=rawX P:=by
  rw [h.undo P,map_add,map_mul,ha,hd,hx]

theorem Chart.quarter (h:Chart (ι ℚ_[p] m) a d l) (hl:‖l‖<1)
    (ha:g a=a) (hd:g d=d) (hl':g l=l)
    (hu:‖projected a d P‖=1) (hn:P≠0) (he:doubles l (projected a d P) 1)
    {w:PadicAlgCl p} (hw:w^2=d) (hsg:g w=AstraSelmer.sign (PadicAlgCl p) s*w) :
    act m g P=(s:ℤ) • P:=by
  have hx:g (projected a d P)=projected a d P:=
    doubles.special_unique hl ((local_isometry _ _).trans hu) hu (map_double he hl') he
  apply from_sign (h.raw_fixed ha hd hx)
  let y:=d*projected a d P*(projected a d P-1)*w
  have hey:rawY P^2=y^2:=by
    unfold y
    rw [h.original hn,he.transverse (norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)),mul_pow _ w,hw]
    ring
  have gy:g y=AstraSelmer.sign (PadicAlgCl p) s*y:=by
    unfold y
    rw [map_mul,map_mul,map_mul,map_sub,map_one,hd,hx,hsg]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hey with h|h
  · rw [h,gy]
  rw [h,map_neg,gy,mul_neg]

theorem Chart.quarter_axis (h:Chart (ι ℚ_[p] m) a d l) (hl:‖l‖<1)
    (ha:g a=a) (hd:g d=d) (hl':g l=l)
    (hp:U.point 1≠0) (hz:projected a d (U.point 1)=1)
    (hu:‖projected a d (U.point 2)‖=1)
    {w:PadicAlgCl p} (hw:w^2=d) (hsg:g w=AstraSelmer.sign (PadicAlgCl p) s*w) :
    act m g (U.point 2)=(s:ℤ) • U.point 2:=by
  have hh:=h.progress hp 0
  change doubles l (projected a d (U.point 2)) (projected a d (U.point 1)) at hh
  rw [hz] at hh
  exact h.quarter hl ha hd hl' hu (top_ne hp 1) hh hw hsg

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.quarter_axis
end

/- Red 220 / DotsWeilAxisSign: static source joined before first elaboration. -/
/-! Inertia acts through one sign at all levels, rather than a sign
chosen independently on each finite axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve WeierstrassCurve AstraSelmer G5.AstraTate
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime] {m:ℚ_[p]} {a d l:PadicAlgCl p}
variable {P:Geom m} {U:Tower (Geom m)} {g:Γ ℚ_[p]} {s:ℤˣ}

theorem signed_projected (s:ℤˣ) (P:Geom m) :
    projected a d ((s:ℤ) • P)=projected a d P:=by
  rcases Int.units_eq_one_or s with rfl|rfl
  · rw [Units.val_one,one_smul]
  rw [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul]
  cases P <;> rfl

theorem Chart.continue_axis (h:Chart (ι ℚ_[p] m) a d l) (hl:‖l‖<1)
    (h₂:‖(2:PadicAlgCl p)‖=1) (h₄:‖(4:PadicAlgCl p)‖=1)
    (ha:g a=a) (hd:g d=d) (hl':g l=l)
    (hi:∀x:PadicAlgCl p,‖x‖≤1 → ‖g x-x‖<1)
    (hp:U.point 1≠0) (hu:∀n:ℕ,‖projected a d (U.point (n+1))‖=1)
    (n:ℕ) (hn:act m g (U.point (n+2))=(s:ℤ) • U.point (n+2)) :
    act m g (U.point (n+3))=(s:ℤ) • U.point (n+3):=by
  have hz:g (projected a d (U.point (n+2)))=projected a d (U.point (n+2)):=by
    rw [←apply_projected ha hd,hn,signed_projected]
  have h₁:=h.progress hp (n+1)
  have h₂':doubles l (g (projected a d (U.point (n+3)))) (projected a d (U.point (n+2))):=by
    unfold doubles node at h₁ ⊢
    simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat,hz,hl'] using congrArg g h₁
  have hx:=doubles.unique h₂ h₄ hl ((local_isometry _ _).trans (hu (n+2)))
    (hu (n+2)) (hu (n+1)) (h.distinct hp hl h₄ hu n) (hi _ (hu (n+2)).le) h₂' h₁
  apply from_double (h.raw_fixed ha hd hx)
  · rw [U.step,U.step]
    exact top_ne hp n
  rw [U.step]
  exact hn

theorem Chart.all_axis (h:Chart (ι ℚ_[p] m) a d l) (hl:‖l‖<1)
    (h₂:‖(2:PadicAlgCl p)‖=1) (h₄:‖(4:PadicAlgCl p)‖=1)
    (ha:g a=a) (hd:g d=d) (hl':g l=l)
    (hi:∀x:PadicAlgCl p,‖x‖≤1 → ‖g x-x‖<1)
    (hp:U.point 1≠0) (hz:projected a d (U.point 1)=1)
    (hu:∀n:ℕ,‖projected a d (U.point (n+1))‖=1)
    {w:PadicAlgCl p} (hw:w^2=d) (hsg:g w=AstraSelmer.sign (PadicAlgCl p) s*w) :
    ∀n:ℕ,act m g (U.point n)=(s:ℤ) • U.point n:=by
  have hq:=h.quarter_axis hl ha hd hl' hp hz (hu 1) hw hsg
  rintro (_|(_|n))
  · rw [U.origin,act_zero,smul_zero]
  · rw [←U.step 1,act_add,hq,smul_add]
  induction n with
  | zero=>exact hq
  | succ n ih=>exact h.continue_axis hl h₂ h₄ ha hd hl' hi hp hu n ih

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.Chart.continue_axis
#print axioms DotsWeil.FixedOdd.Node.Chart.all_axis
end

/- Red 206 / DotsWeilNonSquare: static source joined before first elaboration. -/
/-! At every odd local place a genuine unramified unit y with f y = −y
is present in the same dyadic cyclotomic tower. It will certify that a
lifted generator of inertia changes the sign of the ramified square root. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame AstraSelmer MulAction Filter Finset
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {b:GI} {Q:Ideal ZI} {f t:Γ ℚ_[p]}

theorem root_action {n d:ℕ} {z:Ω ℚ_[p]} (hz:IsPrimitiveRoot z (2^n))
    {g:Γ ℚ_[p]} (hg:(unitsG ℚ_[p] g).val=(d:ℤ_[2])) : g z=z^d:=by
  have hh:=cyclotomicCharacter.spec 2
    (MulSemiringAction.toRingAut (Γ ℚ_[p]) (Ω ℚ_[p]) g) z hz.pow_eq_one
  change g z=z^(G5.AstraTate.digits n (unitsG ℚ_[p] g).val).val at hh
  rw [hg,map_natCast] at hh
  rw [hh]
  apply (hz.isOfFinOrder (by positivity : 2^n≠0)).pow_eq_pow_iff_modEq.mpr
  rw [←hz.eq_orderOf]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)

theorem anti_unit [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
    (ho:p≠2) (hf:Chosen p b Q f) :
    ∃y:PadicAlgCl p,Radical ℚ_[p] y ∧ ‖y‖=1 ∧ f y = -y ∧
      ∀g:Γ ℚ_[p],InQ Q (atVertex p b g) → g y=y:=by
  have hp₂:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  obtain ⟨n,k,hk,hp'⟩:=Nat.exists_eq_two_pow_mul_odd
    (show p-1≠0 by have :=hp.out.one_lt;omega)
  obtain ⟨y,hy⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (2^(n+1))
  have h₀:y^(2^(n+1):ℕ)=1:=hy.pow_eq_one
  have h₁:y^(2^n:ℕ) = -1:=by
    have h₂:(y^(2^n:ℕ))^2=1:=by rw [←pow_mul,←pow_succ,h₀]
    rcases sq_eq_one_iff.mp h₂ with h|h
    · have h₃:=Nat.le_of_dvd (by positivity) (hy.dvd_of_pow_eq_one _ h)
      rw [pow_succ] at h₃
      have : 0<(2:ℕ)^n:=by positivity
      omega
    exact h
  refine ⟨y,⟨n+1,fun g=>by rw [h₀,map_one]⟩,?_,?_,?_⟩
  · have h₂:=congrArg norm h₀
    rw [norm_pow,norm_one] at h₂
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one
      (by positivity : (2:ℕ)^(n+1)≠0)).mp (h₂.trans (one_pow _).symm)
  · have hd:(unitsG ℚ_[p] f).val=(p:ℤ_[2]):=by
      rw [compare_units b,cyc_frob hp.out hp₂
        (show AbsoluteFrob p (atVertex p b f) from ⟨Q,hQ,hc,hf⟩)]
    have h₃:p=2^n*k+1:=by have :=hp.out.one_lt;omega
    exact (root_action hy hd).trans (by rw [show y^p=y^(2^n*k+1:ℕ) from congrArg (fun n:ℕ=>y^n) h₃,pow_succ,pow_mul,h₁,hk.neg_one_pow,neg_one_mul])
  · intro g hg
    have hd:(unitsG ℚ_[p] g).val=((1:ℕ):ℤ_[2]):=by
      rw [compare_units b,cyc_trivial hp₂
        (show AtInertia p (atVertex p b g) from ⟨Q,hQ,hc,hg⟩),Nat.cast_one] <;> rfl
    exact (root_action hy hd).trans (pow_one y)

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.root_action
#print axioms DotsWeil.FixedOdd.anti_unit
end

/- Red 207 / DotsWeilRootLift: static source joined before first elaboration. -/
/-! A square root of the rational prime must be moved by the tame
generator, even when that generator is selected in the presence of
an independent affine observation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame AstraSelmer MulAction Filter Finset
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {b:GI} {Q:Ideal ZI} {f t:Γ ℚ_[p]}

theorem no_odd_value {z:PadicAlgCl p} (hv:‖z‖ ^ 2=‖(p:PadicAlgCl p)‖)
    (h:∀g:Γ ℚ_[p],g z=z) : False:=by
  obtain ⟨q,rfl⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k:=ℚ_[p]) z).mpr h
  rw [PadicAlgCl.norm_extends p,←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,
    PadicAlgCl.norm_extends p] at hv
  have hq:q≠0:=by
    intro hz
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at hv
    exact (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero :
      (p:ℚ_[p])≠0)).ne hv
  rw [sq,Padic.norm_eq_zpow_neg_valuation hq,← zpow_add₀
    (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℝ)≠0),Padic.norm_p,←zpow_neg_one] at hv
  have he:=(zpow_right_inj₀ (by exact_mod_cast hp.out.pos : 0<(p:ℝ))
    (by exact_mod_cast hp.out.one_lt.ne' : (p:ℝ)≠1)).mp hv
  omega

private theorem fixes_powers {z:Ω ℚ_[p]} {g:Γ ℚ_[p]} (hz:g z=z)
    (n:ℕ) : (g^n) z=z:=by
  induction n with
  | zero=>rfl
  | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,hz,ih]

theorem changes_root {x y:PadicAlgCl p} (hx:x^2=(p:PadicAlgCl p)) (hy:‖y‖=1)
    (hyf:f y= -y) (hyt:t y=y)
    (h:∀g:Γ ℚ_[p],∃i j:ℕ,g x=(t^i*f^j) x ∧ g y=(t^i*f^j) y) :
    t x= -x:=by
  have hc (g:Γ ℚ_[p]):g x=x ∨ g x= -x:=by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,hx,map_natCast]
  have hv : ‖x‖^2=‖(p:PadicAlgCl p)‖:=by rw [←norm_pow,hx]
  rcases hc t with ht|ht
  · exfalso
    rcases hc f with hf|hf
    · apply no_odd_value hv
      intro g
      obtain ⟨i,j,hg,_⟩:=h g
      rw [hg,AlgEquiv.mul_apply,fixes_powers hf,fixes_powers ht]
    · have h₁:f (x*y)=x*y:=by rw [map_mul,hf,hyf,neg_mul_neg]
      have h₂:t (x*y)=x*y:=by rw [map_mul,ht,hyt]
      apply no_odd_value (z:=x*y) (by rw [norm_mul,hy,mul_one,hv])
      intro g
      obtain ⟨i,j,hg,hg'⟩:=h g
      rw [map_mul,hg,hg',←map_mul,AlgEquiv.mul_apply,fixes_powers h₁,fixes_powers h₂]
  exact ht

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.no_odd_value
#print axioms DotsWeil.FixedOdd.changes_root
end

/- Red 208 / DotsWeilJointRoot: static source joined before first elaboration. -/
/-! Choose the finite tame ray after adjoining the ramified square root.
The same generator acts on the actual cocycle and changes the sign
of the prescribed square root. No substitution of a second prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame AstraSelmer MulAction Filter Finset
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p a e:ℕ} [hp:Fact p.Prime] {b:GI} {Q:Ideal ZI} {f t:Γ ℚ_[p]}

open DotsCT.OddBound
variable {V:Type} [AddCommGroup V] [Finite V]
variable {R:Γ ℚ_[p]→*AddMonoid.End V} {z:Γ ℚ_[p]→V}
theorem see_joint (ho:p≠2) (b:GI) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (f:Γ ℚ_[p]) (hf:Chosen p b Q f)
    (hz:Law R z) (hc:Loc z) (ht:∀x:V,Loc (fun g=>R g x)) (he:∀x:V,(2:ℕ)^e • x=0)
    (ha:∀(g:Γ ℚ_[p]) (x:V),R (g^(2^a:ℕ)) x=x) :
    ∃(t:Γ ℚ_[p]) (x:PadicAlgCl p), Seen b Q R z f t ∧ x^2=(p:PadicAlgCl p) ∧ t x= -x:=by
  have hpow:∀x:(affine hz).range,x^(2^(a+e):ℕ)=1:=by
    rintro ⟨u,f,rfl⟩
    let t:=f^(2^a:ℕ)
    have rt (i:ℕ) (x:V):R (t^i) x=x:=fixed_iter R t (ha f x) i
    have hw:z (t^(2^e:ℕ))=0:=by
      rw [hz.iterate,tube]
      simp only [rt,sum_const,card_range,he]
    apply Subtype.ext
    change affine hz f ^ (2^(a+e):ℕ)=1
    rw [←map_pow,pow_add (2:ℕ) a e,pow_mul]
    apply Equiv.ext
    intro x
    change z (t^(2^e:ℕ))+R (t^(2^e:ℕ)) x=x
    rw [hw,zero_add,rt]
  obtain ⟨y,hy,hy₁,hy₂,hy₃⟩:=anti_unit ho hf
  obtain ⟨x,hx,hx',_⟩:= (cuts_exists (show (p:ℚ_[p])≠0 from Nat.cast_ne_zero.mpr hp.out.ne_zero)).choose_spec
  rw [map_natCast] at hx'
  have hx₀:Radical ℚ_[p] x:=⟨1,fun g=>by rw [pow_one,hx',map_natCast]⟩
  obtain ⟨P,hP,hP',q,hq,hq',hr⟩:=preserve_pair _ (affine_near hz hc ht)
    (show IsPGroup 2 (affine hz).range from fun u=>⟨a+e,hpow u⟩) hx₀ hy
  obtain ⟨k,hk⟩:=IsPGroup.iff_card.mp hq'
  have hxP (u:P):u^(2^k:ℕ)=1:=by rw [←hk];exact pow_card_eq_one'
  obtain ⟨t,hit,hi,gen,rel⟩:=prescribed_pair ho b Q hs f hf q hq hxP
  have hrep (g:Γ ℚ_[p]) : ∃i j:ℕ, q g=q (t^i*f^j):=by
    obtain ⟨i,j,h⟩:=gen g
    exact ⟨i,j,by rw [map_mul,map_pow,map_pow];exact h⟩
  have xneg:t x= -x:=by
    apply changes_root hx' hy₁ hy₂ (hy₃ t hit)
    intro g
    obtain ⟨i,j,h⟩:=hrep g
    exact ⟨i,j,(hr _ _ h).2⟩
  have hi' (g:Γ ℚ_[p]) (hg:InQ Q (atVertex p b g)) :
      ∃i:ℕ,z g=z (t^i) ∧ R g=R (t^i):=by
    obtain ⟨i,h⟩:=hi g hg
    rw [←map_pow] at h
    exact ⟨i,affine_cut hz (hr _ _ h).1⟩
  rw [←map_pow,←map_mul,←map_mul] at rel
  obtain ⟨he',he''⟩:=affine_cut hz (hr _ _ rel).1
  refine ⟨t,x,⟨hit,hi',?_,?_,singular hz he',
    singular_iff hz {g:Γ ℚ_[p]|InQ Q (atVertex p b g)} hit hi'⟩,hx',xneg⟩
  · intro g
    obtain ⟨i,j,h⟩:=hrep g
    exact ⟨i,j,affine_cut hz (hr _ _ h).1⟩
  intro u
  rw [←mul_run,he'',mul_run]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.see_joint
end

/- Red 221 / DotsWeilValue: static source joined before first elaboration. -/
/-! Detect the sign on each square root using the normalized valuation,
without adjoining a second local field or changing the chosen prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

theorem odd_two (ho:p≠2) : ‖(2:PadicAlgCl p)‖=1:=by
  have h:‖(2:ℚ_[p])‖=1:=by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr ho)
  have hv:=PadicAlgCl.norm_extends p (2:ℚ_[p])
  change ‖ι ℚ_[p] 2‖=‖(2:ℚ_[p])‖ at hv
  rw [map_ofNat,h] at hv
  exact hv

theorem odd_four (ho:p≠2) : ‖(4:PadicAlgCl p)‖=1:=by
  rw [show (4:PadicAlgCl p)=2*2 by norm_num,norm_mul,odd_two ho,one_mul]

theorem no_inertial_flip (ho:p≠2) (hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖g z-z‖<1)
    (hn:‖x‖=‖y‖) (hy:y≠0) (hx':g x=x) (hy':g y= -y) : False:=by
  have hz:‖x/y‖=1:=by rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr hy)]
  have hs:=hi _ hz.le
  rw [map_div₀,hx',hy',div_neg,show -(x/y)-x/y= -(2*(x/y)) by ring,norm_neg,norm_mul,
    odd_two ho,hz,one_mul] at hs
  exact lt_irrefl _ hs

theorem rational_norm (hd:D≠0) :
    ‖ι ℚ_[p] D‖=‖(p:PadicAlgCl p)‖^D.valuation:=by
  have hs:‖(p:PadicAlgCl p)‖=‖(p:ℚ_[p])‖:=by
    rw [←PadicAlgCl.norm_extends p (p:ℚ_[p])]
    change ‖(p:PadicAlgCl p)‖=‖ι ℚ_[p] p‖
    rw [map_natCast]
  rw [hs,←norm_zpow,Padic.norm_p_zpow]
  exact (PadicAlgCl.norm_extends p D).trans (Padic.norm_eq_zpow_neg_valuation hd)

theorem same_size (hd:D≠0) (hx:x^2=ι ℚ_[p] D) (hy:y^2=(p:PadicAlgCl p)) :
    ‖x‖=‖y^D.valuation‖:=by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
  rw [←norm_pow,←norm_pow,hx,rational_norm hd,←norm_zpow]
  rw [sq,←mul_zpow,←sq,hy]

theorem fixed_even (ho:p≠2) (hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖g z-z‖<1)
    (hd:D≠0) (hx:x^2=ι ℚ_[p] D) (he:Even D.valuation) : g x=x:=by
  obtain ⟨n,hn⟩:=he
  let w:PadicAlgCl p:=(p:PadicAlgCl p)^n
  have hw:‖x‖=‖w‖:=by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [←norm_pow,hx,rational_norm hd,hn,zpow_add₀
      (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:PadicAlgCl p)≠0)),sq]
    unfold w
    rw [norm_zpow]
  have hw':g w=w:=by unfold w;rw [map_zpow₀,map_natCast]
  have heq:(g x)^2=x^2:=by rw [←map_pow,hx];exact g.commutes _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
  · exact h
  have hx₀:x≠0:=by
    intro hz;rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hx
    exact hd ((ι ℚ_[p]).injective (by rw [map_zero,hx]))
  exact (no_inertial_flip ho hi hw.symm hx₀ hw' h).elim

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.no_inertial_flip
#print axioms DotsWeil.FixedOdd.Node.same_size
#print axioms DotsWeil.FixedOdd.Node.fixed_even
end

/- Red 222 / DotsWeilFrobSign: static source joined before first elaboration. -/
/-! The Frobenius sign for an even valuation is the actual square-class
sign in the local field. It is determined before choosing a cocycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

theorem norm_odd_flip (ho:p≠2) (hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖g z-z‖<1)
    (hy:y^2=(p:PadicAlgCl p)) (hy':g y= -y)
    {n:ℕ} (hn:Odd n) (hx:‖x‖^2=‖(p:PadicAlgCl p)‖^n) : g x≠x:=by
  have hz:y≠0:=by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ)≠0)] at hy
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:PadicAlgCl p)≠0) hy.symm
  have hu:‖x‖=‖y^n‖:=by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [hx,←norm_pow,←norm_pow,←pow_mul,mul_comm n 2,pow_mul,hy]
  exact fun h=>no_inertial_flip ho hi hu (pow_ne_zero _ hz) h
    (by rw [map_pow,hy',hn.neg_pow])

theorem moved_odd (ho:p≠2) (hi:∀z:PadicAlgCl p,‖z‖≤1 → ‖g z-z‖<1)
    (hy:y^2=(p:PadicAlgCl p)) (hy':g y= -y)
    (hd:D≠0) (hx:x^2=ι ℚ_[p] D) (he:Odd D.valuation) : g x= -x:=by
  have hz:y≠0:=by
    intro hv
    rw [hv,zero_pow (by decide : (2:ℕ)≠0)] at hy
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:PadicAlgCl p)≠0) hy.symm
  have hq:(g x)^2=x^2:=by rw [←map_pow,hx];exact g.commutes _
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hq).resolve_left fun h=>
    no_inertial_flip ho hi (same_size hd hx hy) (zpow_ne_zero _ hz) h
      (by rw [map_zpow₀,hy',he.neg_zpow])

variable [Q.IsPrime] [CharP (ZI ⧸ Q) p]

theorem chosen_sign (ho:p≠2) (H:Branch p b Q i) (hf:Chosen p b Q f)
    (hd:D≠0) (hx:x^2=ι ℚ_[p] D) (he:Even D.valuation) :
    f x=AstraSelmer.sign (PadicAlgCl p) (localSign D)*x:=by
  obtain ⟨χ,hχ⟩:=cuts_exists hd
  rw [hχ.action hx f]
  suffices χ f=localSign D by rw [this]
  have eq:χ=1 ↔ IsSquare D:=by simpa using hχ.eq_iff (cuts_one (k:=ℚ_[p]))
  unfold localSign
  split
  · rename_i hs
    rw [eq.mpr hs] <;> rfl
  rename_i hn
  have hc:DotsCurve.Tower.Loc χ:=by
    intro g
    filter_upwards [(χ.continuous.tendsto g).eventually
      ((isOpen_discrete ({χ g}:Set ℤˣ)).eventually_mem (Set.mem_singleton _))] with y hy
    exact hy
  rcases Int.units_eq_one_or (χ f) with h|h
  · exfalso
    apply hn
    apply eq.mp
    apply ContinuousMonoidHom.ext
    intro g
    obtain ⟨t,n,ht,hg⟩:=prime_frob (p:=p) (atVertex p b).toMonoidHom
      (atVertex p b).continuous Q H.stable f hf χ.toMonoidHom hc g
    have ht':χ t=1:=by
      apply AstraSelmer.sign_inj (PadicAlgCl p)
      apply mul_right_cancel₀ (show x≠0 by
        intro hv
        rw [hv,zero_pow (by decide : (2:ℕ)≠0)] at hx
        exact hd ((ι ℚ_[p]).injective (by rw [map_zero,hx])))
      rw [←hχ.action hx t,AstraSelmer.sign_one,one_mul]
      exact fixed_even ho (fun z hz=>H.inertia ht hz) hd hx he
    change χ g=χ t*χ f^n at hg
    rw [ht',h,one_pow,one_mul] at hg
    exact hg
  exact h

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.norm_odd_flip
#print axioms DotsWeil.FixedOdd.Node.moved_odd
#print axioms DotsWeil.FixedOdd.Node.chosen_sign
end

/- Red 223 / DotsWeilTangentSign: static source joined before first elaboration. -/
/-! The unit tangent test uses −d.  The fourth-root multiplier changes
its Frobenius sign by exactly p modulo 4, uniformly for odd p. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob AstraRay DotsCT.Tame
open Filter MulAction
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime] {m D:ℚ_[p]} {x y:PadicAlgCl p} {g f t:Γ ℚ_[p]}
variable {b:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl p}

open G5.AstraOnePlace DotsCurve.Center.Receiver.CM.Dyadic
variable [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]

theorem fourth_action (ho:p≠2) (hf:Chosen p b Q f) :
    ∃(u:ℤˣ) (v:PadicAlgCl p),
      ((u:ℤ):ZMod (2^2))=(p:ZMod (2^2)) ∧ v^2= -1 ∧ f v=AstraSelmer.sign (PadicAlgCl p) u*v:=by
  obtain ⟨v,hv⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (2^2)
  have hv₁:v^2= -1:=by
    have hw:(v^2)^2=1:=by rw [←pow_mul];exact hv.pow_eq_one
    exact (sq_eq_one_iff.mp hw).resolve_left (fun he=>
      (by decide : ¬ (2:ℕ)^2∣2) (hv.dvd_of_pow_eq_one _ he))
  have hp₂:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hv₂:f v=v^p:=by
    apply root_action (n:=2) hv
    rw [compare_units b,cyc_frob hp.out hp₂
      (show AbsoluteFrob p (atVertex p b f) from ⟨Q,hQ,hc,hf⟩)]
  have hu (d:ℕ) (hd:p%4=d%4) :
      v^p=v^d ∧ (p:ZMod (2^2))=(d:ZMod (2^2)):=by
    have he:p≡d [MOD 2^2]:=hd
    refine ⟨?_,(ZMod.natCast_eq_natCast_iff _ _ _).mpr he⟩
    apply (hv.isOfFinOrder (by decide : (2:ℕ)^2≠0)).pow_eq_pow_iff_modEq.mpr
    rw [←hv.eq_orderOf]
    exact he
  have ht:p%2=1:=Nat.odd_iff.mp (hp.out.odd_of_ne_two ho)
  rcases (show p%4=1 ∨ p%4=3 by omega) with h|h
  · obtain ⟨he,hc'⟩:=hu 1 h
    refine ⟨1,v,?_,hv₁,?_⟩
    · rw [hc'] <;> norm_num
    · rw [hv₂,he,pow_one,AstraSelmer.sign_one,one_mul]
  obtain ⟨he,hc'⟩:=hu 3 h
  refine ⟨-1,v,?_,hv₁,?_⟩
  · rw [hc'] <;> decide
  · rw [hv₂,he,show v^3=v^2*v from pow_succ _ _,hv₁,AstraSelmer.sign_neg_one]

theorem sign_relation (ho:p≠2) (H:Branch p b Q i) (hf:Chosen p b Q f)
    (hd:D≠0) (he:Even D.valuation) :
    ((localSign D:ℤ):ZMod (2^2))=(p:ZMod (2^2))*((localSign (-D):ℤ):ZMod (2^2)):=by
  obtain ⟨x,hx,hx',_⟩:=(cuts_exists hd).choose_spec
  obtain ⟨u,v,hu,hv,hv'⟩:=fourth_action ho hf
  have hm:(-D).valuation=D.valuation:=by
    have ht:=Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hd)
    rw [norm_neg,Padic.norm_eq_zpow_neg_valuation hd] at ht
    exact (neg_injective ((zpow_right_inj₀ (by exact_mod_cast hp.out.pos : 0<(p:ℝ))
      (by exact_mod_cast hp.out.one_lt.ne' : (p:ℝ)≠1)).mp ht)).symm
  have hn:v≠0:=by intro hz;rw [hz] at hv;norm_num at hv
  have h₁:(x*v)^2=ι ℚ_[p] (-D):=by rw [mul_pow,hx',hv,map_neg,mul_neg_one]
  have h₂:=chosen_sign ho H hf (neg_ne_zero.mpr hd) h₁ (hm.symm ▸ he)
  have hu':localSign (-D)=u*localSign D:=by
    apply AstraSelmer.sign_inj (PadicAlgCl p)
    apply mul_right_cancel₀ (mul_ne_zero hx hn)
    rw [←h₂,map_mul,chosen_sign ho H hf hd hx' he,hv',AstraSelmer.sign_mul]
    ring
  have h₃:u*localSign (-D)=localSign D:=by rw [hu',←mul_assoc,Int.units_mul_self,one_mul]
  rw [←hu]
  exact (congrArg (fun a:ℤˣ=>((a:ℤ):ZMod (2^2))) h₃.symm).trans
    (by rw [Units.val_mul,Int.cast_mul])

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.fourth_action
#print axioms DotsWeil.FixedOdd.Node.sign_relation
end
