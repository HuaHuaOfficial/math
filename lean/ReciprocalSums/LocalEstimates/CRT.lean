import ReciprocalSums.LocalEstimates.Unram

/-! Combine the two single lattice tests without claiming the separately
chosen homotheties coincide.  The ratio is a global unit and hence ±1. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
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


theorem ray_down (h:k∣t) : ray t J c ≤ ray k J c := by
  obtain ⟨l,rfl⟩:=h
  rintro _ ⟨n,y,hy,rfl⟩
  exact ⟨n,(l:A)*y,J.mul_mem_left _ hy,by rw [Nat.cast_mul,mul_assoc]⟩

theorem ray_crt (h:k.Coprime t) (J:Ideal A) (c:A) :
    ray (k*t) J c=ray k J c ⊓ ray t J c := by
  refine le_antisymm (le_inf (ray_down (dvd_mul_right ..)) (ray_down (dvd_mul_left ..))) ?_
  rintro x ⟨⟨m,y,hy,he⟩,⟨n,z,hz,hf⟩⟩
  have cop:IsCoprime (k:ℤ) (t:ℤ):=by rw [Int.isCoprime_iff_nat_coprime];simpa using h
  obtain ⟨q,r,hr⟩:=cop
  have eq:(q:A)*k+(r:A)*t=1:=by
    have h':=congrArg (Int.cast : ℤ→A) hr
    push_cast at h'
    exact h'
  refine ⟨q*k*n+r*t*m,(q:A)*z+(r:A)*y,J.add_mem (J.mul_mem_left _ hz)
    (J.mul_mem_left _ hy),?_⟩
  calc
    x = ((q:A)*k+(r:A)*t)*x := by rw [eq,one_mul]
    _ = (q:A)*k*(c*n+(t:A)*z) + (r:A)*t*(c*m+(k:A)*y) := by rw [add_mul,←he,←hf]
    _ = _ := by push_cast;ring

theorem ray_image (gen:Generator J k c) (hd:t∣k) :
    imageAt k J c ⊤ (std t A)=ray t J c := by
  obtain ⟨u,hku⟩:=hd
  subst k
  ext x
  constructor
  · rintro ⟨_,⟨z,y,_,rfl⟩,v,hv,rfl⟩
    rw [Ideal.mul_top] at hv
    exact ⟨z,c*y+(u:A)*v,J.add_mem (J.mul_mem_right _ gen.mem) (J.mul_mem_left _ hv),
      by rw [Nat.cast_mul];ring⟩
  rintro ⟨z,y,hy,rfl⟩
  obtain ⟨w,a,ha,rfl⟩:=gen.full y hy
  refine ⟨(z:A)+(t:A)*w,⟨z,w,Submodule.mem_top,by ring⟩,
    (t:A)*a,by rw [Ideal.mul_top];exact J.mul_mem_left _ ha,?_⟩
  rw [Nat.cast_mul]
  ring

theorem ray_ideal (g:Generator J k c)
    (eq:scale u (ray k J c)=scale v (std k A)) :
    Ideal.span {u}*J=Ideal.span {v} := by
  have gs:Generator (⊤:Ideal A) k 1:=simple Submodule.mem_top (w:=(0:A)) (by ring)
  have ha:=le_antisymm (ideal_le g gs.mem eq.le) (ideal_le gs g.mem eq.ge)
  simpa only [Ideal.mul_top] using ha

theorem scale_chain (a b:A) (H:AddSubgroup A) :
    scale a (scale b H)=scale (a*b) H := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by change a*b*y=a*(b*y);rw [mul_assoc]⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨b*y,⟨y,hy,rfl⟩,by change a*(b*y)=a*b*y;rw [mul_assoc]⟩

theorem scale_sign (a:A) (H:AddSubgroup A) : scale (-a) H=scale a H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨-y,H.neg_mem hy,by change a*(-y)= -a*y;rw [mul_neg,neg_mul]⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨-y,H.neg_mem hy,by change -a*(-y)=a*y;rw [neg_mul_neg]⟩

variable [IsDomain A]

theorem scale_meet {a:A} (ha:a≠0) (H V:AddSubgroup A) :
    scale a (H⊓V)=scale a H ⊓ scale a V := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hv⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,⟨y,hv,rfl⟩⟩
  rintro ⟨⟨y,hy,rfl⟩,⟨z,hz,he⟩⟩
  have hzy:z=y:=mul_left_cancel₀ ha he
  exact ⟨y,⟨hy,hzy ▸ hz⟩,rfl⟩

theorem scales_synchronized (unit:∀x:A,IsUnit x→x=1 ∨ x= -1)
    {a b:A} (g:Generator J k c) (g':Generator J t c)
    (hu:u≠0) (hv:v≠0) (ha:a≠0)
    (eq:scale u (ray k J c)=scale v (std k A))
    (eq':scale a (ray t J c)=scale b (std t A)) (h:k.Coprime t) :
    scale (a*u) (ray (k*t) J c)=scale (a*v) (std (k*t) A) := by
  have hi:Ideal.span {a*v}=Ideal.span {u*b}:=by
    rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
      ←ray_ideal g eq,←ray_ideal g' eq']
    ac_rfl
  obtain ⟨w,hw⟩:=Ideal.span_singleton_eq_span_singleton.mp hi
  have hz:scale (u*b) (std t A)=scale (a*v) (std t A):=by
    rw [←hw]
    rcases unit w.val w.isUnit with h|h
    · rw [h,mul_one]
    rw [h,mul_neg_one,scale_sign]
  have hk:scale (a*u) (ray k J c)=scale (a*v) (std k A):=by
    rw [←scale_chain,←scale_chain,eq]
  have ht:scale (a*u) (ray t J c)=scale (a*v) (std t A):=by
    rw [mul_comm a u,←scale_chain,eq',scale_chain,hz]
  unfold std at *
  rw [ray_crt h,ray_crt h,scale_meet (mul_ne_zero ha hu),scale_meet (mul_ne_zero ha hv),hk,ht]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
