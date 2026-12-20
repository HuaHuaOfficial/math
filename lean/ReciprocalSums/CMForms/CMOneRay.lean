import ReciprocalSums.CMForms.CMShiftPair

/-! One ray is sufficient for all moduli-k tests.
In this file H may be a completely arbitrary additive sublattice
between kI and I. In particular we never assume stability under A. -/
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


def ray (k:ℕ) (J:Ideal A) (c:A) : AddSubgroup A where
  carrier := {x|∃z:ℤ,∃y∈J,x=c*(z:A)+(k:A)*y}
  zero_mem' := ⟨0,0,J.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨z,y,hy,rfl⟩ ⟨w,v,hv,rfl⟩
    exact ⟨z+w,y+v,J.add_mem hy hv,by rw [Int.cast_add];ring⟩
  neg_mem' := by
    rintro _ ⟨z,y,hy,rfl⟩
    exact ⟨-z,-y,J.neg_mem hy,by rw [Int.cast_neg];ring⟩

def imageAt (k:ℕ) (J:Ideal A) (c:A) (I:Ideal A) (H:AddSubgroup A) : AddSubgroup A where
  carrier := {x|∃z∈H,∃y∈J*I,x=c*z+(k:A)*y}
  zero_mem' := ⟨0,H.zero_mem,0,(J*I).zero_mem,by ring⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,y,hy,rfl⟩ ⟨w,hw,v,hv,rfl⟩
    exact ⟨z+w,H.add_mem hz hw,y+v,(J*I).add_mem hy hv,by ring⟩
  neg_mem' := by
    rintro _ ⟨z,hz,y,hy,rfl⟩
    exact ⟨-z,H.neg_mem hz,-y,(J*I).neg_mem hy,by ring⟩

def Full (k:ℕ) (I:Ideal A) (H:AddSubgroup A) : Prop :=
  H≤I.toAddSubgroup ∧ ∀x∈I,(k:A)*x∈H

def std (k:ℕ) (A:Type) [CommRing A] := ray k (⊤:Ideal A) 1

theorem ray_in (hc:c∈J) : ray k J c ≤ J.toAddSubgroup := by
  rintro _ ⟨z,y,hy,rfl⟩
  exact J.add_mem (J.mul_mem_right _ hc) (J.mul_mem_left _ hy)

theorem ray_base (k:ℕ) (J:Ideal A) (c:A) : c∈ray k J c :=
  ⟨1,0,J.zero_mem,by simp⟩

theorem ray_tail {y:A} (hy:y∈J) : (k:A)*y∈ray k J c :=
  ⟨0,y,hy,by simp⟩

theorem std_full (k:ℕ) (A:Type) [CommRing A] : Full k ⊤ (std k A) :=
  ⟨ray_in (by simp),fun _ hy=>ray_tail hy⟩

theorem std_image (hc:c∈J) :
    imageAt k J c ⊤ (std k A)=ray k J c := by
  ext x
  constructor
  · rintro ⟨_,⟨z,y,_,rfl⟩,v,hv,rfl⟩
    rw [Ideal.mul_top] at hv
    exact ⟨z,c*y+v,J.add_mem (J.mul_mem_right _ hc) hv,by ring⟩
  · rintro ⟨z,y,hy,rfl⟩
    exact ⟨z,⟨z,0,by simp,by ring⟩,y,by simpa only [Ideal.mul_top] using hy,rfl⟩

theorem restrict_generator (gen:Generator J (k*t) c) : Generator J k c := by
  refine ⟨gen.mem,?_⟩
  intro x hx
  obtain ⟨w,y,hy,rfl⟩:=gen.full x hx
  exact ⟨w,(t:A)*y,J.mul_mem_left _ hy,by rw [Nat.cast_mul,mul_assoc]⟩

theorem moves (gen:Generator J (k*t) c) (hi:(t:A)∈I) (hh:Full k I H) :
    Moves (k*t) c J H (imageAt k J c I H) := by
  intro x
  constructor
  · rintro ⟨z,hz,y,hy,rfl⟩
    obtain ⟨w,hw,v,hv,rfl⟩:=gen.product y hy
    refine ⟨z+(k:A)*w,H.add_mem hz (hh.2 _ hw),(k:A)*v,J.mul_mem_left _ hv,?_⟩
    rw [Nat.cast_mul];ring
  · rintro ⟨z,hz,y,hy,rfl⟩
    exact ⟨z,hz,y*(t:A),Ideal.mul_mem_mul hy hi,by rw [Nat.cast_mul];ring⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Detect the simultaneous homothety of the *entire*
level diagram on the single lattice ℤ+kA. The determinant of the
lift is not inserted by hand. -/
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


theorem ideal_le (hc:Generator J k c) (hd:d∈P)
    (eq:scale u (ray k J c) ≤ scale v (ray k P d)) :
    Ideal.span {u}*J ≤ Ideal.span {v}*P := by
  have test (x:A) (hx:x∈ray k J c) : u*x∈Ideal.span {v}*P := by
    obtain ⟨w,hw,he⟩:=eq (show u*x∈scale u (ray k J c) from ⟨x,hx,rfl⟩)
    exact Ideal.mem_span_singleton_mul.mpr ⟨w,ray_in hd hw,he⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Ideal.mem_span_singleton_mul.mp hx
  obtain ⟨w,z,hz,rfl⟩:=hc.full y hy
  rw [mul_add,←mul_assoc u c w]
  exact (Ideal.span {v}*P).add_mem
    ((Ideal.span {v}*P).mul_mem_right _ (test c (ray_base k J c))) (test _ (ray_tail hz))

theorem image_le (hc:Generator J k c) (hd:d∈P) (hf:Full k I H)
    (eq:scale u (ray k J c) ≤ scale v (ray k P d)) :
    scale u (imageAt k J c I H) ≤ scale v (imageAt k P d I H) := by
  have he : Ideal.span {u}*(J*I)≤Ideal.span {v}*(P*I) := by
    rw [←mul_assoc,←mul_assoc]
    exact Ideal.mul_mono_left (ideal_le hc hd eq)
  obtain ⟨_,⟨t,z,hz,rfl⟩,ht⟩:=eq (show u*c∈scale u (ray k J c) from
    ⟨_,ray_base k J c,rfl⟩)
  change v*(d*(t:A)+(k:A)*z)=u*c at ht
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
  have hy' : u*y∈Ideal.span {v}*(P*I) :=
    he (Ideal.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩)
  obtain ⟨w,hw,hwe⟩:=Ideal.mem_span_singleton_mul.mp hy'
  refine ⟨d*((t:A)*x)+(k:A)*(z*x+w),⟨(t:A)*x,?_,z*x+w,?_,rfl⟩,?_⟩
  · simpa only [zsmul_eq_mul] using H.zsmul_mem hx t
  · exact (P*I).add_mem (Ideal.mul_mem_mul hz (hf.1 hx)) hw
  · change v*(d*((t:A)*x)+(k:A)*(z*x+w))=u*(c*x+(k:A)*y)
    linear_combination x*ht + (k:A)*hwe

theorem single_test (hc:Generator J k c) (hd:Generator P k d)
    (eq:scale u (ray k J c)=scale v (ray k P d)) (hf:Full k I H) :
    scale u (imageAt k J c I H)=scale v (imageAt k P d I H) :=
  le_antisymm (image_le hc hd.mem hf eq.le) (image_le hd hc.mem hf eq.ge)

def reduce (P:Ideal A) (I:Ideal A) (H:AddSubgroup A) : AddSubgroup A :=
  H ⊓ (P*I).toAddSubgroup

theorem simple {w:A} (hd:d∈P) (he:d=1+(k:A)*w) : Generator P k d := by
  refine ⟨hd,?_⟩
  intro x hx
  exact ⟨x,-(w*x),P.neg_mem (P.mul_mem_left _ hx),by rw [he];ring⟩

theorem simple_image {w:A} (hd:d∈P) (he:d=1+(k:A)*w) (hf:Full k I H) :
    imageAt k P d I H=reduce P I H := by
  ext x
  constructor
  · rintro ⟨z,hz,y,hy,rfl⟩
    refine ⟨?_,(P*I).add_mem (Ideal.mul_mem_mul hd (hf.1 hz)) ((P*I).mul_mem_left _ hy)⟩
    rw [he,add_mul,one_mul,mul_assoc]
    exact H.add_mem (H.add_mem hz (hf.2 _ (I.mul_mem_left _ (hf.1 hz))))
      (hf.2 _ (Ideal.mul_le_right hy))
  · rintro ⟨hz,hy⟩
    exact ⟨x,hz,-(w*x),(P*I).neg_mem ((P*I).mul_mem_left _ hy),by rw [he];ring⟩

theorem reduce_full (P:Ideal A) (h:Full k I H) :
    Full k (P*I) (reduce P I H) :=
  ⟨fun _ hx=>hx.2,fun _ hx=>⟨h.2 _ (Ideal.mul_le_right hx),(P*I).mul_mem_left _ hx⟩⟩

theorem reduce_mul (J P I:Ideal A) (H:AddSubgroup A) :
    reduce J (P*I) (reduce P I H) = reduce (J*P) I H := by
  ext x
  change ((x∈H ∧ x∈P*I) ∧ x∈J*(P*I)) ↔ x∈H ∧ x∈(J*P)*I
  rw [mul_assoc]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,Ideal.mul_le_right h.2⟩,h.2⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
