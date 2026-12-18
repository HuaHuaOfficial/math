import ReceiverSplitSlices
import ReceiverIdealLog

/-! The old CM class number is odd. Principalization at one split prime
therefore removes the representative-dependent cocycle at EVERY two-power
precision. The sign of a generator cancels before taking discrete logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Angle
open scoped Classical
open AstraQuadraticOrder Ideal
variable {A:Type} [CommRing A] {r h:ℕ} [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h))}
    {x y:A} {u v:(ZMod r)ˣ}

def lg (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h))) (u:(ZMod r)ˣ) : ZMod (2^h) :=
  (L u).toAdd

theorem lg_mul (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h))) (u v:(ZMod r)ˣ) :
    lg L (u*v) = lg L u + lg L v := by unfold lg;rw [map_mul];rfl

theorem lg_pow (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h))) (u:(ZMod r)ˣ) (n:ℕ) :
    lg L (u^n) = n * lg L u := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul];unfold lg;rw [map_one];rfl
  | succ n ih => rw [pow_succ,lg_mul,ih,Nat.cast_succ,add_mul,one_mul]

def Ratio (P:Split A r) (x:A) (u:(ZMod r)ˣ) : Prop :=
  P.l x=(u:ZMod r)*P.r x ∧ P.r x ≠ 0

theorem Ratio.ofUnits (hx:IsUnit (P.l x)) (hx':IsUnit (P.r x)) :
    Ratio P x (hx.unit/hx'.unit) := by
  refine ⟨?_,hx'.ne_zero⟩
  rw [div_eq_mul_inv,Units.val_mul,mul_assoc]
  change P.l x=P.l x * (↑(hx'.unit⁻¹) * ↑(hx'.unit))
  rw [←Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]

theorem Ratio.mul (hx:Ratio P x u) (hy:Ratio P y v) : Ratio P (x*y) (u*v) := by
  unfold Ratio
  rw [map_mul,map_mul,hx.1,hy.1,Units.val_mul]
  exact ⟨by ring,mul_ne_zero hx.2 hy.2⟩

theorem Ratio.pow (hx:Ratio P x u) (n:ℕ) : Ratio P (x^n) (u^n) := by
  unfold Ratio
  rw [map_pow,map_pow,hx.1,mul_pow,Units.val_pow_eq_pow_val]
  exact ⟨rfl,pow_ne_zero _ hx.2⟩

theorem Ratio.cancel (hx:Ratio P x u) (hy:Ratio P y v)
    (hz:∃z:Aˣ,x*z=y)
    (hu:∀a:A, IsUnit a→a=1 ∨ a= -1) : u=v := by
  obtain ⟨z,rfl⟩:=hz
  apply Units.ext
  apply mul_right_cancel₀ hx.2
  have hh:=hy.1
  rw [map_mul,map_mul,hx.1] at hh
  rcases hu _ z.isUnit with he|he <;> simpa [he] using hh

variable [IsDedekindDomain A] [Fintype (ClassGroup A)]
   {I J:Ideal A} {a b:ZMod (2^h)} {N q:ℕ} {R:Reps A N q}

def HasAngle (P:Split A r) (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h)))
    (I:Ideal A) (a:ZMod (2^h)) : Prop :=
  ∃x:A,I^Fintype.card (ClassGroup A)=span {x} ∧
    ∃u:(ZMod r)ˣ, Ratio P x u ∧ (Fintype.card (ClassGroup A):ZMod (2^h))*a=lg L u

theorem odd_unit (h:ℕ) (he:Odd (Fintype.card (ClassGroup A))) :
    IsUnit (Fintype.card (ClassGroup A):ZMod (2^h)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_right.mpr he).pow_right _)

theorem HasAngle.exists (P:Split A r) (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h)))
    (he:Odd (Fintype.card (ClassGroup A))) (hi:Clean I r) :
    ∃a,HasAngle P L I a := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := Hilbert.Supplies.ideal P hi 1 1
  change x∈I at hx
  have hn : I≠0 := by
    intro e
    rw [e] at hx
    have hx₀:x=0:=hx
    simp [hx₀] at hx₁
  obtain ⟨y,hy⟩ := power_generator hn
  let d:=Fintype.card (ClassGroup A)
  have hm:x^d∈span {y} := hy ▸ Ideal.pow_mem_pow hx d
  have hm' (e:A→+*ZMod r) (h₁:e x=1) : IsUnit (e y) :=
    isUnit_of_dvd_unit (map_dvd e (mem_span_singleton.mp hm)) (by simp [h₁])
  have ht:=Ratio.ofUnits (P:=P) (hm' P.l hx₁) (hm' P.r hx₂)
  obtain ⟨a,ha⟩ := ((odd_unit h he).dvd : (d:ZMod (2^h))∣lg L ((hm' P.l hx₁).unit/(hm' P.r hx₂).unit))
  exact ⟨a,y,hy,_,ht,ha.symm⟩

theorem HasAngle.unique (he:Odd (Fintype.card (ClassGroup A)))
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ha:HasAngle P L I a) (hb:HasAngle P L I b) : a=b := by
  obtain ⟨x,hx,u,hu',h₁⟩:=ha
  obtain ⟨y,hy,v,hv,h₂⟩:=hb
  have huv := hu'.cancel hv (span_singleton_eq_span_singleton.mp (hx.symm.trans hy)) hu
  exact (odd_unit h he).mul_left_cancel (by rw [h₁,h₂,huv])

theorem HasAngle.mul (hi:HasAngle P L I a) (hj:HasAngle P L J b) :
    HasAngle P L (I*J) (a+b) := by
  obtain ⟨x,hx,u,hu,h₁⟩:=hi
  obtain ⟨y,hy,v,hv,h₂⟩:=hj
  exact ⟨x*y,by rw [mul_pow,hx,hy,span_singleton_mul_span_singleton],
    u*v,hu.mul hv,by rw [mul_add,h₁,h₂,lg_mul]⟩

theorem HasAngle.span (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h))) (hx:Ratio P x u) :
    HasAngle P L (Ideal.span {x}) (lg L u) :=
  ⟨x^Fintype.card (ClassGroup A),by rw [span_singleton_pow],_,hx.pow _,(lg_pow L u _).symm⟩

def Based (P:Split A r) (R:Reps A N q) (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h)))
    (a:ClassGroup A→ZMod (2^h)) := ∀i,HasAngle P L (R.rep i).val (a i)

theorem based (P:Split A r) (R:Reps A N q) (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h)))
    (he:Odd (Fintype.card (ClassGroup A))) (hr:∀i,Clean (R.rep i).val r) :
    ∃a,Based P R L a := by
  choose a ha using fun i=>HasAngle.exists P L he (hr i)
  exact ⟨a,ha⟩

def addr (L:(ZMod r)ˣ →* Multiplicative (ZMod (2^h)))
    (a:ClassGroup A→ZMod (2^h)) (i:ClassGroup A) (t:(ZMod r)ˣ) := a i-lg L t

theorem turn (he:Odd (Fintype.card (ClassGroup A)))
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) {a:ClassGroup A→ZMod (2^h)} (ha:Based P R L a)
    {i j:ClassGroup A} {w:(ZMod r)ˣ}
    (hxy:Ideal.span {x}*((R.rep j).val*(R.rep i).val)=Ideal.span {y}*(R.rep (j*i)).val)
    (hxl:IsUnit (P.l x)) (hxr:IsUnit (P.r x))
    (hyl:IsUnit (P.l y)) (hyr:IsUnit (P.r y))
    (hw:P.l x*P.r y=(w:ZMod r)*P.r x*P.l y)
    (d t:(ZMod r)ˣ) :
    addr L a (j*i) (w*d*t) = addr L a i t + addr L a j d := by
  have hx:=Ratio.ofUnits (P:=P) hxl hxr
  have hy:=Ratio.ofUnits (P:=P) hyl hyr
  have hw' : hxl.unit/hxr.unit=w*(hyl.unit/hyr.unit) := by
    apply Units.ext
    apply mul_right_cancel₀ (mul_ne_zero hxr.ne_zero hyr.ne_zero)
    rw [Units.val_mul]
    calc
      _ = P.l x * P.r y := (mul_assoc _ _ _).symm.trans (congrArg (· * P.r y) hx.1.symm)
      _ = _ := by
        refine (hw.trans (congrArg (fun z=>(w:ZMod r)*P.r x*z) hy.1)).trans ?_
        ring
  have h₁:=(HasAngle.span L hx).mul ((ha j).mul (ha i))
  rw [hxy] at h₁
  have h₂:=HasAngle.unique he hu h₁ ((HasAngle.span L hy).mul (ha (j*i)))
  rw [hw',lg_mul] at h₂
  unfold addr
  rw [lg_mul,lg_mul]
  linear_combination -h₂

#print axioms HasAngle.exists
#print axioms HasAngle.unique
#print axioms based
#print axioms turn
end DotsCurve.Center.Receiver.CM.AxisPair.Angle