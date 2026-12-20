import ReciprocalSums.CMForms.CMOneRay

/-! Test an ideal action on one CM order and recover
the simultaneous translation on all lattices at the same level. -/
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


def invJ (o:Oriented A f) (H:AddSubgroup A) : ℂ :=
  (cusp (H.map o.i.toAddMonoidHom))⁻¹

def coordJ (ιc:AA→+*ℂ) (o:Oriented A f) (H:AddSubgroup A) : AA :=
  Function.invFun ιc (invJ o H)

def Hits (ιc:AA→+*ℂ) (o:Oriented A f) (k:ℕ) (g:cutGroup χ) (P:Ideal A) : Prop :=
  ∀ (I:Ideal A),I≠0 → ∀ H:AddSubgroup A, Full k I H →
    g.val (coordJ ιc o H)=coordJ ιc o (reduce P I H)

theorem hits_one : Hits ιc o k (1:cutGroup χ) 1 := by
  intro I hi M hm
  have e : reduce 1 I M=M := by
    unfold reduce
    rw [one_mul,inf_eq_left.mpr hm.1]
  rw [e]
  rfl

theorem hits_lower {w:cutGroup χ} (hg:Hits ιc o t w P) (ht:k∣t) :
    Hits ιc o k w P := by
  intro I hi M hm
  apply hg I hi M
  refine ⟨hm.1,?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ := ht
  rw [Nat.cast_mul,mul_assoc]
  exact hm.2 _ (I.mul_mem_left _ hx)

theorem invJ_eq {M:AddSubgroup A} (o:Oriented A f)
    (hu:u≠0) (hv:v≠0) (e:scale u H=scale v M) : invJ o H=invJ o M := by
  have hu₀ : o.i u ≠ 0 := fun h' => hu (o.inj (h'.trans (map_zero _).symm))
  have hv₀ : o.i v ≠ 0 := fun h' => hv (o.inj (h'.trans (map_zero _).symm))
  unfold invJ
  rw [←cusp_scale _ hu₀,scale_image,e,←scale_image,cusp_scale _ hv₀]

private theorem from_scale (o:Oriented A f) {L M:AddSubgroup A}
    (hn:∃x∈L,x≠0) {u:ℂ} (hu:u≠0)
    (he:scale u (L.map o.i.toAddMonoidHom)=M.map o.i.toAddMonoidHom) :
    ∃a b:A,a≠0 ∧ b≠0 ∧ scale a L=scale b M := by
  obtain ⟨b,hb,hb'⟩ := hn
  have hb₀ : o.i b ≠ 0 := fun h' => hb' (o.inj (h'.trans (map_zero _).symm))
  have ha : u * o.i b ∈ M.map o.i.toAddMonoidHom := by
    rw [← he]
    exact ⟨o.i b,⟨b,hb,rfl⟩,rfl⟩
  obtain ⟨a,ha,ha'⟩ := ha
  change o.i a = u * o.i b at ha'
  refine ⟨a,b,fun e => (mul_ne_zero hu hb₀) (by rw [← ha',e,map_zero]),hb',?_⟩
  have hh : (scale a L).map o.i.toAddMonoidHom =
      (scale b M).map o.i.toAddMonoidHom := by
    rw [← scale_image,← scale_image,← he,scale_mul,ha',mul_comm u]
  ext z
  constructor
  · intro hz
    have hm : o.i z ∈ (scale b M).map o.i.toAddMonoidHom := by
      rw [← hh];exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hw'⟩ := hm
    exact o.inj hw' ▸ hw
  intro hz
  have hm : o.i z ∈ (scale a L).map o.i.toAddMonoidHom := by
    rw [hh];exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hm
  exact o.inj hw' ▸ hw


theorem invJ_scale [Fact p.Prime] [CharZero A] {M:AddSubgroup A}
    (o:Oriented A f) (hk:0<k) (ht:0<t)
    (hh:∀x:A,(k:A)*x∈H) (hm:∀x:A,(t:A)*x∈M)
    (he:invJ o H=invJ o M) : ∃u v:A,u≠0 ∧ v≠0 ∧ scale u H=scale v M := by
  obtain ⟨L,hL⟩:=Distinguish.chart_subgroup o H hk hh
  obtain ⟨P,hP⟩:=Distinguish.chart_subgroup o M ht hm
  obtain ⟨c,hc,ec⟩:=Distinguish.cusp_equal L P (by
    rw [hL,hP]
    exact inv_injective he)
  rw [hL,hP] at ec
  apply from_scale o _ hc ec
  exact ⟨_,hh 1,by rw [mul_one]; exact Nat.cast_ne_zero.mpr hk.ne'⟩

theorem hits_mul [IsDedekindDomain A] {w v:cutGroup χ} (hw:Hits ιc o k w J) (hv:Hits ιc o k v P)
    (hp:P≠0) : Hits ιc o k (w*v) (J*P) := by
  intro I hi M hm
  change w.val (v.val (coordJ ιc o M)) = _
  rw [hv I hi M hm, hw _ (mul_ne_zero hp hi) _ (reduce_full P hm), reduce_mul]

theorem full_wide (ht:(t:A)∈I) (hf:Full k I H) (x:A) :
    ((k*t:ℕ):A)*x∈H := by
  rw [Nat.cast_mul,mul_assoc]
  exact hf.2 _ (I.mul_mem_right x ht)

theorem ray_full (hc:c∈J) : Full k J (ray k J c) :=
  ⟨ray_in hc,fun _ hy=>ray_tail hy⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! One actual Galois action controls *all* old lattices,
including non-O-stable source, target and intermediate even subquotients.
No assumption of class field reciprocity. -/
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


variable [Fact p.Prime]

theorem moved (T:R.Factor (k*t)) (r:R.PlaceAt J)
    (hc:o.i c=r.scale*T.c) (gen:Generator J (k*t) c) (ht:(t:A)∈I) (hf:Full k I H) :
    ιc (coordJ ιc o H)=invJ o H ∧
    ιc (g (coordJ ιc o H))=invJ o (imageAt k J c I H) := by
  obtain ⟨x,hx,hx'⟩ := transport_ideal T r hc (full_wide ht hf) (moves gen ht hf)
  change ιc x=invJ o H at hx
  change ιc (g x)=invJ o (imageAt k J c I H) at hx'
  unfold coordJ
  rw [←hx,Function.leftInverse_invFun ιc.injective x]
  exact ⟨rfl,hx'⟩

variable [CharZero A] [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

omit [Fact p.Prime] [CharZero A] in
theorem norm_pos (hi:I≠0) : 0<Ideal.absNorm I :=
  Ideal.absNorm_pos_of_nonZeroDivisors ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩

theorem simultaneous (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ)
    (hk:0<k) (hi:I≠0) (hf:Full k I H) :
    ιc (coordJ ιc o H)=invJ o H ∧
    ∃ (J:Ideal A) (c:A), J≠0 ∧ Generator J k c ∧
      ιc (w.val (coordJ ιc o (std k A)))=invJ o (ray k J c) ∧
      ιc (w.val (coordJ ιc o H))=invJ o (imageAt k J c I H) := by
  obtain ⟨R⟩:=motion h B hp hχ w
  obtain ⟨r⟩:=R.itself
  obtain ⟨T⟩:=R.factor (Nat.mul_pos hk (norm_pos hi))
  obtain ⟨c,hc,gen⟩:=r.generator T
  have h₁:=moved T r hc gen (Ideal.absNorm_mem I) hf
  have h₂:=(moved T r hc gen (Submodule.mem_top : (Ideal.absNorm I:A)∈(⊤:Ideal A))
    (std_full k A)).2
  rw [std_image gen.mem] at h₂
  exact ⟨h₁.1,_,c,R.integral_ne,restrict_generator gen,h₂,h₁.2⟩

theorem real_j (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k) (hi:I≠0) (hf:Full k I H) :
    ιc (coordJ ιc o H)=invJ o H :=
  (simultaneous h B hp hχ 1 hk hi hf).1

theorem observed (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ)
    (hk:0<k) (hP:P≠0) {z:A} (hd:d∈P) (he:d=1+(k:A)*z)
    (hobs:ιc (w.val (coordJ ιc o (std k A)))=invJ o (reduce P ⊤ (std k A))) :
    Hits ιc o k w P := by
  intro I hi M hf
  obtain ⟨_,J,c,hJ,gen,e,f⟩:=simultaneous h B hp hχ w hk hi hf
  rw [←simple_image hd he (std_full k A),std_image hd] at hobs
  obtain ⟨u,v,hu,hv,eq⟩:=invJ_scale o
    (Nat.mul_pos hk (norm_pos hJ)) (Nat.mul_pos hk (norm_pos hP))
    (full_wide (Ideal.absNorm_mem J) (ray_full gen.mem))
    (full_wide (Ideal.absNorm_mem P) (ray_full hd)) (e.symm.trans hobs)
  have hmove:=invJ_eq o hu hv (single_test gen (simple hd he) eq hf)
  rw [simple_image hd he hf] at hmove
  apply ιc.injective
  rw [f,hmove,real_j h B hp hχ hk (mul_ne_zero hP hi) (reduce_full P hf)]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! All CM readouts with a fixed lattice bound form a finite
set even when the ideal and its norm are unrestricted. -/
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


def pool (ιc:AA→+*ℂ) (o:Oriented A f) (k:ℕ) : Set AA :=
  {x | ∃ I:Ideal A, I≠0 ∧ ∃ U:AddSubgroup A, Full k I U ∧ x=(coordJ ιc o U)⁻¹}

theorem image_full (hc:c∈J) (hf:Full k I H) :
    Full k (J*I) (imageAt k J c I H) := by
  refine ⟨?_,fun x hx=>⟨0,H.zero_mem,x,hx,by ring⟩⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (J*I).add_mem (Ideal.mul_mem_mul hc (hf.1 hx)) ((J*I).mul_mem_left _ hy)

variable [IsDedekindDomain A]

theorem pass_full (hf:Full k I H) (hv:v≠0)
    (he:Ideal.span {u} * I=Ideal.span {v} * J) :
    ∃ M:AddSubgroup A, Full k J M ∧ scale u H=scale v M := by
  let M: AddSubgroup A := (scale u H).comap (AddMonoidHom.mulLeft v)
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · rintro x ⟨y,hy,hy'⟩
    have hx : v*x∈Ideal.span {v}*J := by
      rw [←he]
      exact Ideal.mem_span_singleton_mul.mpr ⟨y,hf.1 hy,hy'⟩
    obtain ⟨z,hz,hz'⟩:=Ideal.mem_span_singleton_mul.mp hx
    exact mul_left_cancel₀ hv hz' ▸ hz
  · intro x hx
    have hx' : v*x∈Ideal.span {u}*I := by
      rw [he]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hz'⟩:=Ideal.mem_span_singleton_mul.mp hx'
    refine ⟨_,hf.2 _ hz,?_⟩
    change u*((k:A)*z)=v*((k:A)*x)
    linear_combination (k:A)*hz'
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hx : u*y∈Ideal.span {v}*J := by
        rw [←he]
        exact Ideal.mem_span_singleton_mul.mpr ⟨y,hf.1 hy,rfl⟩
      obtain ⟨z,hz,hz'⟩:=Ideal.mem_span_singleton_mul.mp hx
      exact ⟨z,⟨y,hy,hz'.symm⟩,hz'⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy

variable [CharZero A] [Ring.HasFiniteQuotients A]

theorem all_finite (hk:0<k) (hi:I≠0) : {U:AddSubgroup A|Full k I U}.Finite := by
  let P:Ideal A:=Ideal.span {((k*Ideal.absNorm I:ℕ):A)}
  have hp:P≠⊥:=by
    intro hz
    exact (Nat.cast_ne_zero.mpr (Nat.mul_pos hk (norm_pos hi)).ne' :
      ((k*Ideal.absNorm I:ℕ):A)≠0) (Ideal.span_singleton_eq_bot.mp hz)
  let := Ring.HasFiniteQuotients.finiteQuotient hp
  let mv:AddSubgroup A→Set (A ⧸ P):=fun U=>Ideal.Quotient.mk P '' (U:Set A)
  have back (U:AddSubgroup A) (hu:Full k I U) (x:A) :
      Ideal.Quotient.mk P x∈mv U ↔ x∈U := by
    refine ⟨?_,fun hx=>⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,he⟩
    have hxy : x-y∈P:=Ideal.Quotient.eq.mp he.symm
    obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp hxy
    have hh : x-y∈U:=by rw [hz]; exact full_wide (Ideal.absNorm_mem I) hu z
    simpa only [sub_add_cancel] using U.add_mem hh hy
  refine Set.Finite.of_finite_image (f:=mv) (Set.toFinite _) ?_
  intro L hL M hM he
  ext x
  rw [←back L hL,he,back M hM]

theorem pool_finite [Fintype (ClassGroup A)] (ιc:AA→+*ℂ) (o:Oriented A f) (hk:0<k) :
    (pool ιc o k).Finite := by
  obtain ⟨S⟩:Nonempty (Reps A 1 1):=reps_exist (by decide) (by decide)
  let F:AddSubgroup A→AA:=fun M=>(coordJ ιc o M)⁻¹
  let T:=fun i:ClassGroup A => {U:AddSubgroup A|Full k (S.rep i).val U}
  have ht (i:ClassGroup A) : (T i).Finite :=
    all_finite hk (nonZeroDivisors.ne_zero (S.rep i).property)
  apply ((Set.finite_iUnion ht).image F).subset
  rintro _ ⟨I,hi,H,hf,rfl⟩
  let G:(Ideal A)⁰:=⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let i:=ClassGroup.mk0 G
  have hc:ClassGroup.mk0 G=ClassGroup.mk0 (S.rep i):=(S.at_class i).symm
  obtain ⟨u,v,hu,hv,he⟩:=ClassGroup.mk0_eq_mk0_iff.mp hc
  obtain ⟨M,hm,eq⟩:=pass_full hf hv he
  refine ⟨M,Set.mem_iUnion.mpr ⟨i,hm⟩,?_⟩
  unfold F coordJ
  rw [invJ_eq o hu hv eq]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! A finite table stable under all automorphisms fixing K. -/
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


variable [Fact p.Prime] [CharZero A] [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

theorem pool_stable (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) (hk:0<k)
    {x:AA} (hx:x∈pool ιc o k) : w.val x∈pool ιc o k := by
  obtain ⟨I,hi,H,hf,rfl⟩:=hx
  obtain ⟨_,J,c,hJ,gen,_,e⟩:=simultaneous h B hp hχ w hk hi hf
  refine ⟨J*I,mul_ne_zero hJ hi,_,image_full gen.mem hf,?_⟩
  rw [map_inv₀]
  apply congrArg Inv.inv
  apply ιc.injective
  rw [e,real_j h B hp hχ hk (mul_ne_zero hJ hi) (image_full gen.mem hf)]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
