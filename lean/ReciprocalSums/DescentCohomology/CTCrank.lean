import ReciprocalSums.DescentCohomology.CTHarbour

/-!
# Recovery at a fixed ramified angle

The inverse formula for the genuine logarithm has no kernel at a primitive
angle.  Only the angular component is required. No unramified order occurs
in the scalar needed to pass from a full table to its odd component.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.AxisPair
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "k₂" => ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h N:ℕ} {Z:Points (m:K₂)→+K₂}
    {ζ:A₂} {α:I N→Tate.U N} {γ:I N→G₂}
    {B:Type} [AddCommGroup B] [Fintype B]
    {f:G₂} {c:Oˣ} {v:ℕ→L}

theorem rebuilt_weight (μ:High.Mark ζ α γ) (hζ:IsPrimitiveRoot ζ (2^(N+2):ℕ))
    (q:I N→+B) (x:L) (d:B) (p:B→O) (η:AddChar B K₂) (ξ:Pulse.Test N)
    (he:∀t,ξ t=η (-q t)) :
    weighted η id (rebuilt γ ζ q f x h d p) =
       Tate.kernel ξ (High.branch hζ) 1 * (phase f x (2^h) (η d) *
         weighted η id (pulse (fun i=>(p i:k₂)))) := by
  rw [←weave_weight,←μ.value hζ]
  unfold High.reading weighted rebuilt
  simp only [id,Function.comp_apply]
  conv_lhs => simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  rw [sum_mul]
  refine sum_congr rfl fun t _=>?_
  rw [mul_sum]
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight (q t))]
  refine sum_congr rfl fun i _=>?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul,he,map_neg q t,neg_neg]
  unfold betaRow
  ring

def gateValue (hζ:IsPrimitiveRoot ζ (2^(N+2):ℕ))
    (c:Oˣ) (f:G₂) (v:ℕ→L) (d:I N×I h) (θ:Pulse.Test N) (η:Pulse.Test h) :=
  Pulse.phase c (High.branch hζ) θ * phase f (v h) (2^h) (Pulse.duplex θ η d)

theorem gate_ne (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (c:Oˣ) (hv:Compatible f v) (d:I (n+1)×I h) (hh:n+1≤h)
    {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive) (η:Pulse.Test h) :
    gateValue hζ c f v d θ η ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · have H:= Pulse.phase_pair c (Nat.succ_pos n) (High.branch_primitive hζ) ht
    intro hz
    rw [hz,zero_mul] at H
    exact (pow_ne_zero _ (show (2:K₂)≠0 by norm_num)) H.symm
  · let a:= Pulse.duplex θ η
    have hz:a d^(2^h:ℕ)=1:=by
      rw [←AddChar.map_nsmul_eq_pow,exposed hh d,AddChar.map_zero_eq_one]
    intro hz'
    have hnorm:=phase_unit h (hv.2 h).1 hz (char_finite a d).2
    change phase f (v h) (2^h) (a d)=0 at hz'
    rw [hz',norm_zero] at hnorm
    exact zero_ne_one hnorm

def listen (m:ℚ) (Z:Points (m:K₂)→+K₂) (η:AddChar B K₂) :
    (B→Geom (m:k₂))→+K₂ where
  toFun Y:=weighted η id (Z ∘ local_view m ∘ Y)
  map_zero' := by simp [weighted]
  map_add' X Y := by
    simp only [weighted,Function.comp_apply,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem Rebuilt.listens {q:I N×I h→Geom (m:k₂)} {p:I N×I h→O}
    {d:I N×I h}
    (hr:Rebuilt m Z q γ ζ (inertiaAddress c N h) f (v h) h d p)
    (μ:High.Mark ζ α γ) (hζ:IsPrimitiveRoot ζ (2^(N+2):ℕ))
    (θ:Pulse.Test N) (η:Pulse.Test h) :
    listen m Z (Pulse.duplex θ η) q = gateValue hζ c f v d θ η * facet p θ η := by
  have he:=rebuilt_weight (f:=f) (h:=h) μ hζ (inertiaAddress c N h)
    (v h) d p (Pulse.duplex θ η) (Pulse.coefficient c θ) (ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.turn c θ η)
  have hw:rebuilt γ ζ (inertiaAddress c N h) f (v h) h d p=Z ∘ local_view m ∘ q:=funext hr
  rw [hw,←mul_assoc] at he
  exact he

theorem listen_shift (m:ℚ) (Z:Points (m:K₂)→+K₂) (η:AddChar B K₂)
    (Y:B→Geom (m:k₂)) (a:B) :
    listen m Z η (fun i=>Y (i-a))=η a*listen m Z η Y:=by
  have he:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.relabel η id (Z ∘ local_view m ∘ Y) (Equiv.addRight (-a)) (-a) (fun _=>rfl)
  rw [neg_neg] at he
  change weighted η id (fun i=>Z (local_view m (Y (i-a))))=η a*weighted η id (Z ∘ local_view m ∘ Y)
  rw [show (fun i=>Z (local_view m (Y (i-a))))=
    (Z ∘ local_view m ∘ Y) ∘ (Equiv.addRight (-a)) by
      funext i
      simp only [Function.comp_apply,Equiv.coe_addRight,sub_eq_add_neg]]
  exact he

def shroud (n:ℕ) : ℕ := 2^(n+1) * 2^(n+1+2) * 2

def filtered (m:ℚ) (Y:I (n+1)×I h→Geom (m:k₂)) :=
  (2:ℕ)^(n+1) • framed m Y

theorem listen_filtered (m:ℚ) (Z:Points (m:K₂)→+K₂)
    {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive) (η:Pulse.Test h)
    (Y:I (n+1)×I h→Geom (m:k₂)) :
    listen m Z (Pulse.duplex θ η) (filtered m Y)=
      (shroud n:K₂)*listen m Z (Pulse.duplex θ η) Y:=by
  let j:=halfAddress n h
  let V:=fun i=>Y (i-j)
  have he:framed m Y=(2:ℕ)^(n+1+2) • (Y-V):=by
    funext i
    have hj:-j=j:=neg_eq_iff_add_eq_zero.mpr (half_twice n h)
    simp only [framed,oddRow,Pi.smul_apply,V,sub_eq_add_neg,hj]
    rfl
  have hj:Pulse.duplex θ η j= -1:=by
    change θ (2^n)*η 0=_
    rw [Tate.Wire.primitive_half ht,AddChar.map_zero_eq_one,mul_one]
  have hv:listen m Z (Pulse.duplex θ η) V= -listen m Z (Pulse.duplex θ η) Y:=by
    unfold V
    rw [listen_shift m Z _ Y j,hj,neg_one_mul]
  rw [filtered,he,map_nsmul,map_nsmul,map_sub,hv,nsmul_eq_mul,nsmul_eq_mul,shroud]
  push_cast
  ring


/-- A signed integral linear or quadratic Euler numerator.
Examples are (q,a_q,1), (q,±1,0), (1,0,0). -/
structure Numerator where
  base : ℤ
  trace : ℤ
  high : ℤ

def Numerator.eval (a:Numerator) {R:Type} [CommRing R] (w:R) :=
  (a.base:R)-a.trace*w+a.high*w^2

def cascade {J R:Type} [CommRing R] (l:List J) (a:J→Numerator) (w:J→R) : R :=
  (l.map fun j=>(a j).eval (w j)).prod

variable {J:Type} {M:Type} [AddCommGroup M]

def slide (d:B) (X:B→M) (i:B) := X (i-d)

def Numerator.remove (a:Numerator) (d:B) (X:B→M) : B→M :=
  a.base • X - a.trace • slide d X + a.high • slide (d+d) X

def eraseAt (l:List J) (a:J→Numerator) (w:J→B) (X:B→M) : B→M :=
  l.foldr (fun j Y => (a j).remove (w j) Y) X

theorem listen_erase (m:ℚ) (Z:Points (m:K₂)→+K₂) (η:AddChar B K₂)
    (l:List J) (a:J→Numerator) (w:J→B) (Y:B→Geom (m:k₂)) :
    listen m Z η (eraseAt l a w Y)=cascade l a (η ∘ w)*listen m Z η Y:=by
  induction l with
  | nil => simp [cascade,eraseAt]
  | cons j l ih =>
    change listen m Z η ((a j).remove (w j) (eraseAt l a w Y))=
      (a j).eval (η (w j))*cascade l a (η ∘ w)*listen m Z η Y
    have hsl (b:B) : listen m Z η (slide b (eraseAt l a w Y))=η b*listen m Z η (eraseAt l a w Y):=
      listen_shift m Z η (eraseAt l a w Y) b
    simp only [Numerator.remove,map_add,map_sub,map_zsmul,hsl,
      AddChar.map_add_eq_mul,zsmul_eq_mul,ih,Numerator.eval]
    ring

theorem cover_eq {Q V H R:I (n+1)×I h→Geom (m:k₂)}
    {x y z:I (n+1)×I h→O} {r:ℕ} {b:ℤ} {w:J→I (n+1)×I h}
    {a:J→Numerator} {l:List J}
    {η:Pulse.Test h} {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive)
    {g:K₂} (hg:g≠0) (Z:Points (m:K₂)→+K₂)
    (hQ:listen m Z (Pulse.duplex θ η) Q=g * facet x θ η)
    (hH:listen m Z (Pulse.duplex θ η) (filtered m H)=g * facet y θ η)
    (hR:listen m Z (Pulse.duplex θ η) (filtered m R)=g * facet z θ η)
    (hL:b • V=eraseAt l a w H)
    (hD:(2:ℕ)^r • R=filtered m V-Q) :
    (shroud n:K₂)*b*facet x θ η =
      (shroud n:K₂)*cascade l a (Pulse.duplex θ η ∘ w)*facet y θ η -
      (2:K₂)^r*b*facet z θ η := by
  have h₁:=congrArg (listen m Z (Pulse.duplex θ η)) hL
  have h₂:=congrArg (listen m Z (Pulse.duplex θ η)) hD
  rw [map_zsmul,zsmul_eq_mul,listen_erase] at h₁
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,map_sub,hQ,listen_filtered m Z ht] at h₂
  rw [listen_filtered m Z ht] at hH hR
  apply mul_left_cancel₀ hg
  linear_combination
    (shroud n:K₂) * b * h₂ +
    (shroud n:K₂)^2 * h₁ +
    (shroud n:K₂) * cascade l a (Pulse.duplex θ η ∘ w) * hH -
    (2:K₂)^r * b * hR

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
