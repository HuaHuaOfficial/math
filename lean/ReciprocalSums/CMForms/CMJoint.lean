import ReciprocalSums.CMForms.CMOneAction
import ReciprocalSums.Descent.SplitPrimes.Slices

/-! A simultaneous representative for both 2- and
r-adic shifts. Its ratio is taken in the direction x I = y J. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {r n q:ℕ} {U V:AddSubgroup A} {x y:A} {P₀:Split A r}
    {t₀ d₀:(ZMod r)ˣ} {D:Fibre e o n} {l:Tate.U n}

def Shift (P:Split A r) (I J:Ideal A) (w:(ZMod r)ˣ) : Prop :=
  ∃ x y:A, Ideal.span {x}*I=Ideal.span {y}*J ∧
    IsUnit (P.l x) ∧ IsUnit (P.r x) ∧ IsUnit (P.l y) ∧ IsUnit (P.r y) ∧
    P.l x * P.r y = (w:ZMod r)*P.r x*P.l y

theorem centers (P:Split A r) (D:Fibre e o n) (hi:Clean I 2) (hr:Clean I r) :
    ∃ x∈I,D.l x=1 ∧ D.r x=1 ∧ P.l x=1 ∧ P.r x=1 := by
  have hi' : Clean I (2^(n+2)) := by
    unfold Clean
    rw [Nat.cast_pow,←Ideal.span_singleton_pow]
    exact hi.pow_right
  have hh : Clean I (2^(n+2)*r) := by
    unfold Clean
    rw [Nat.cast_mul,←Ideal.span_singleton_mul_span_singleton]
    exact hi'.mul_right hr
  obtain ⟨x,hx,y,hy,hxy⟩:=hh.exists
  obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hy
  have he {s:ℕ} (φ:A→+*ZMod s) (hs:s∣2^(n+2)*r) : φ x=1 := by
    have h' := congrArg φ hxy
    rw [map_add,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hs,
      zero_mul,add_zero,map_one] at h'
    exact h'
  exact ⟨x,hx,he _ (dvd_mul_right _ _),he _ (dvd_mul_right _ _),
    he _ (dvd_mul_left _ _),he _ (dvd_mul_left _ _)⟩

theorem ratio_exists {s:ℕ} {a b:ZMod s} (ha:IsUnit a) (hb:IsUnit b) :
    ∃ w:(ZMod s)ˣ, a=(w:ZMod s)*b :=
  ⟨ha.unit*hb.unit⁻¹,by
    change (ha.unit:ZMod s)=((ha.unit*hb.unit⁻¹:(ZMod s)ˣ):ZMod s)*(hb.unit:ZMod s)
    rw [Units.val_mul,mul_assoc,Units.inv_mul,mul_one]⟩

variable [IsDedekindDomain A]

theorem clear_joint (P:Split A r) (D:Fibre e o n) {I J:(Ideal A)⁰}
    (hi:Clean I.val 2) (hj:Clean J.val 2) (hi':Clean I.val r) (hj':Clean J.val r)
    (h:ClassGroup.mk0 I=ClassGroup.mk0 J) :
    ∃x y:A, IsUnit (D.l x) ∧ IsUnit (D.r x) ∧ D.l y=1 ∧ D.r y=1 ∧
      IsUnit (P.l x) ∧ IsUnit (P.r x) ∧ P.l y=1 ∧ P.r y=1 ∧
      Ideal.span {x}*I.val=Ideal.span {y}*J.val := by
  obtain ⟨a,b,_,hb,he⟩:=ClassGroup.mk0_eq_mk0_iff.mp h
  obtain ⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩:=centers P D hi hi'
  obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄⟩:=centers P D hj hj'
  have hz:a*y∈Ideal.span {b}*J.val:=by
    rw [←he];exact Ideal.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩
  have ht:b*w∈Ideal.span {a}*I.val:=by
    rw [he];exact Ideal.mem_span_singleton_mul.mpr ⟨w,hw,rfl⟩
  obtain ⟨x,_,hx⟩:=Ideal.mem_span_singleton_mul.mp hz
  obtain ⟨t,_,ht⟩:=Ideal.mem_span_singleton_mul.mp ht
  have hxt : x*t=y*w:=by
    apply mul_left_cancel₀ hb
    rw [←mul_assoc,hx]
    linear_combination y*ht
  have hunit {s:ℕ} (φ:A→+*ZMod s) (hy:φ y=1) (hw:φ w=1) : IsUnit (φ x) := by
    have ht : φ x*φ t=1:=by rw [←map_mul,hxt,map_mul,hy,hw,one_mul]
    exact ⟨⟨_,φ t,ht,(mul_comm _ _).trans ht⟩,rfl⟩
  refine ⟨x,y,hunit _ hy₁ hw₁,hunit _ hy₂ hw₂,hy₁,hy₂,
    hunit _ hy₃ hw₃,hunit _ hy₄ hw₄,hy₃,hy₄,?_⟩
  apply mul_left_cancel₀ (show Ideal.span {b}≠0 from fun h' => hb (Ideal.span_singleton_eq_bot.mp h'))
  rw [←mul_assoc,Ideal.span_singleton_mul_span_singleton,hx,←Ideal.span_singleton_mul_span_singleton]
  calc
    _ = Ideal.span {y} * (Ideal.span {a} * I.val) := by ac_rfl
    _ = _ := by rw [he];ac_rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! A lattice transport restricts to the translated
vertical slice at r; the same rule holds for a homothety. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {r n q:ℕ} {U V:AddSubgroup A} {x y:A} {P₀:Split A r}
    {t₀ d₀:(ZMod r)ˣ} {D:Fibre e o n} {l:Tate.U n}

theorem generator_ratio (P:Split A r) (gen:Generator J k c)
    (hr:r∣k) (hj:Clean J r) :
    ∃d:(ZMod r)ˣ, IsUnit (P.l c) ∧ P.l c=(d:ZMod r)*P.r c := by
  have h₀:(k:ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  have good (φ:A→+*ZMod r) : IsUnit (φ c) := by
    obtain ⟨x,hx,he⟩:=hj.residue φ
    obtain ⟨u,_,_,hu⟩:=gen.full x hx
    have e : φ c * φ u=1 := by
      simpa only [hu,map_add,map_mul,map_natCast,h₀,zero_mul,add_zero] using he
    exact ⟨⟨_,φ u,e,(mul_comm _ _).trans e⟩,rfl⟩
  obtain ⟨d,hd⟩:=ratio_exists (good P.l) (good P.r)
  exact ⟨d,good P.l,hd⟩

variable [Fact r.Prime]

theorem reslice (P:Split A r) (hr:r∣k) (hl:IsUnit (P.l c))
    (hw:P.l c=(d₀:ZMod r)*P.r c) (mv:Moves k c J U V) (s:ZMod r) :
    Moves k c J (Hilbert.slice P U (some s))
      (Hilbert.slice P V (some ((d₀:ZMod r)*s))) := by
  have h₀ : (k:ZMod r)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hr
  have eq (x y:A) : Hilbert.form P (some ((d₀:ZMod r)*s)) (c*x+(k:A)*y)=0 ↔
      Hilbert.form P (some s) x=0 := by
    rw [Hilbert.form_some,Hilbert.form_some,sub_eq_zero,sub_eq_zero]
    simp only [map_add,map_mul,map_natCast,h₀,zero_mul,add_zero]
    rw [show (d₀:ZMod r)*s*(P.r c*P.r x)=P.l c*(s*P.r x) by rw [hw];ring]
    exact hl.mul_right_inj
  intro z
  rw [Hilbert.slice_mem,mv]
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,he⟩
    exact ⟨x,⟨hx,(eq x y).mp he⟩,y,hy,rfl⟩
  rintro ⟨x,⟨hx,he⟩,y,hy,rfl⟩
  exact ⟨⟨x,hx,y,hy,rfl⟩,(eq x y).mpr he⟩

theorem scale_slice (P:Split A r) (hl:IsUnit (P.l x))
    (hw:P.l x=(d₀:ZMod r)*P.r x) (hl':P.l y=1) (hr':P.r y=1)
    (he:scale x U=scale y V) (s:ZMod r) :
    scale x (Hilbert.slice P U (some s))=
      scale y (Hilbert.slice P V (some ((d₀:ZMod r)*s))) := by
  have eq (v u:A) (h:x*v=y*u) :
      Hilbert.form P (some s) v=0 ↔ Hilbert.form P (some ((d₀:ZMod r)*s)) u=0 := by
    have hl₀ : P.l x*P.l v=P.l u := by rw [←map_mul,h,map_mul,hl',one_mul]
    have hr₀ : P.r x*P.r v=P.r u := by rw [←map_mul,h,map_mul,hr',one_mul]
    rw [Hilbert.form_some,Hilbert.form_some,sub_eq_zero,sub_eq_zero,←hl₀,←hr₀,
      show (d₀:ZMod r)*s*(P.r x*P.r v)=P.l x*(s*P.r v) by rw [hw];ring]
    exact hl.mul_right_inj.symm
  ext z
  constructor
  · rintro ⟨v,⟨hv,hs⟩,rfl⟩
    obtain ⟨u,hu,hu'⟩:=he.le (show x*v∈scale x U from ⟨v,hv,rfl⟩)
    exact ⟨u,⟨hu,(eq v u hu'.symm).mp hs⟩,hu'⟩
  rintro ⟨u,⟨hu,hs⟩,rfl⟩
  obtain ⟨v,hv,hv'⟩:=he.ge (show y*u∈scale y V from ⟨u,hu,rfl⟩)
  exact ⟨v,⟨hv,(eq v u hv').mpr hs⟩,hv'⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
