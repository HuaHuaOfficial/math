import ReciprocalSums.CMForms.CMNativePath

/-! No freeness assumption on indexed CM points.  The
first invariant suffices: use an actual period homothety, and cancel
a *unit at the whole level* before passing to the second lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

def Complete (π:A→+*ZMod N) (H:AddSubgroup A) : Prop :=
  ∃x∈H,IsUnit (π x)

theorem Grid.pass (t:Grid o H c L) {d:ℂ} (s:Grid o J d L)
    (hc:c≠0) (ht:Complete π H) {z:ℂ}
    (hz:∃x∈level π H,c*z=o.i x) :
    ∃y∈level π J,d*z=o.i y := by
  obtain ⟨x,hx,he⟩ := hz
  obtain ⟨y,hy,he'⟩ := (s _).mp ((t _).mpr ⟨x,hx.1,he⟩)
  obtain ⟨a,ha,hu⟩ := ht
  obtain ⟨b,_,hb⟩ := (s _).mp ((t.read hc a).mpr ha)
  have h : a*y=b*x := by
    apply o.inj
    rw [map_mul,map_mul,←he',←hb,←he]
    field_simp <;> ring
  refine ⟨y,⟨hy,?_⟩,he'⟩
  change π y=0
  apply hu.mul_left_cancel
  rw [←map_mul,h,map_mul,show π x=0 from hx.2,mul_zero,mul_zero]

theorem Grid.adjust (t:Grid o H c L) {d:ℂ} (s:Grid o J d L)
    (hc:c≠0) (hd:d≠0) (ht:Complete π H) (hs:Complete π J)
    (v:Grid o (level π H) (N*c) D) : Grid o (level π J) (N*d) D := by
  intro z
  rw [v z, show (N:ℂ)*c*z=c*(N*z) by ring, show (N:ℂ)*d*z=d*(N*z) by ring]
  exact ⟨t.pass s hc ht,s.pass t hd hs⟩

theorem Grid.adjust_scale (t:Grid o H c L) {d:ℂ} (hd:d≠0)
    (h:scale d D.lattice.toAddSubgroup=L.lattice.toAddSubgroup) :
    Grid o H (c*d) D := by
  intro z
  rw [mul_assoc]
  have he : d*z∈L.lattice ↔ z∈D.lattice := by
    change d*z∈L.lattice.toAddSubgroup ↔ _
    rw [←h]
    constructor
    · rintro ⟨y,hy,hz⟩
      have h' : y=z := mul_left_cancel₀ hd hz
      rwa [←h']
    exact fun hz => ⟨z,hz,rfl⟩
  exact he.symm.trans (t _)

theorem Native.align (h:Native o π T c H) {u:ℂ} (s:Native o π S u J)
    (hh:Complete π H) (hj:Complete π J) (he:js T 0=js S 0) :
    ∃ d:ℂ,Native o π T d J := by
  have hL : cusp T.src.lattice.toAddSubgroup=cusp S.src.lattice.toAddSubgroup := by
    rw [←jr_cusp T.top,←jr_cusp S.top]
    change jr T.top.μ=jr S.top.μ at he
    rw [he]
  obtain ⟨d,hd,hd'⟩ := Distinguish.cusp_equal T.src S.src hL
  have gt := s.top.adjust_scale hd hd'
  have hu := mul_ne_zero s.nz hd
  exact ⟨_,hu,gt,h.top.adjust gt h.nz hu hh hj h.bot,s.index⟩

variable [NeZero N]

theorem Native.both (h:Native o π T c H) {u:ℂ} (s:Native o π S u J)
    (hh:Complete π H) (hj:Complete π J) (he:js T 0=js S 0) :
    js T=js S := by
  obtain ⟨_,h'⟩ := h.align s hh hj he
  exact h'.same s

omit [NeZero N] in
theorem Branch.complete [Fact q.Prime] (h:Branch q H J)
    (hn:¬q∣N) (hh:Complete π H) : Complete π J := by
  obtain ⟨x,hx,hu⟩ := hh
  refine ⟨_,h.inc x hx,?_⟩
  rw [map_mul,map_natCast]
  exact ((ZMod.isUnit_iff_coprime q N).mpr
    ((Fact.out:q.Prime).coprime_iff_not_dvd.mpr hn)).mul hu

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Inertia compensates the motion of the new lattice
whenever the first old j is fixed.  The second invariant is carried
along automatically; it is not assigned a separate correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good

variable [NeZero N] [Fact q.Prime] {K:Type} [Field K] {ρ:ZI→+*K}
  {σ:inertiaOver χ ρ} {H' J':AddSubgroup A} {u:ℂ}

omit [NeZero N] in
theorem Native.direction (h:Native o π T c H) (hq:2<q) (hn:¬q∣N)
    (d:Branch q H J) :
    ∃l:Option (ZMod q),Native o π (raised T hq hn l) (q*c) J := by
  obtain ⟨l,ht⟩ := d.to_grid h.top h.nz T.top
  exact ⟨l,h.extend (edge T hq hn l) hn ht⟩

theorem Native.correct (h:Native o π T c H) (h':Native o π S u H')
    (hh:Complete π H) (hj:Complete π H') (d:Branch q H J) (d':Branch q H' J')
    (he:js T 0=js S 0) (hq:2<q) (hn:¬q∣N) (hσ:JOrbit T hq hn σ) :
    ∃ a:ℕ, a<q+1 ∧
      (σ.val^a).val.toRingHom ∘ liftJ ιc (point π o J)=liftJ ιc (point π o J') := by
  obtain ⟨w,hw⟩ := h.align h' hh hj he
  obtain ⟨l,hl⟩ := h.direction hq hn d
  obtain ⟨r,hr⟩ := hw.direction hq hn d'
  obtain ⟨e,_,he',_⟩ := hσ l
  obtain ⟨i,rfl⟩ := e.surjective r
  refine ⟨i.val,i.isLt,?_⟩
  rw [hl.pin,hr.pin]
  exact he' i

theorem Native.period (h:Native o π T c H) (d:Branch q H J)
    (hq:2<q) (hn:¬q∣N) (hσ:JOrbit T hq hn σ) :
    (σ.val^(q+1)).val.toRingHom ∘ liftJ ιc (point π o J)=liftJ ιc (point π o J) := by
  obtain ⟨l,hl⟩ := h.direction hq hn d
  obtain ⟨_,_,_,he⟩ := hσ l
  rw [hl.pin]
  exact he

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! An actual ideal generator acts on every index-q suborder
over the same modulus, even when q divides the representative's norm.
The denominator is not cancelled modulo q. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open ReciprocalSums.ComplexMultiplication.Analytic.Transfer AxisPair.Ray
variable {I:Ideal A} {d:A} {a:ℕ}

theorem cancel_generator [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    (o:Oriented A F) (hi:I≠0) (ha:a=Ideal.absNorm I) (hd:Generator I (k*a) d)
    {x y:A} (h:d*x=((k*a:ℕ):A)*y) : ∃ z:A,x=(k:A)*z := by
  obtain ⟨u,v,he,t,ht⟩ := generator_norm o hi ha hd
  have h₀ : (a:A)≠0 := by rw [ha];exact Nat.cast_ne_zero.mpr (abs_nonzero o hi)
  rw [Nat.cast_mul] at h
  have hx : (u:A)*x=(k:A)*(o.twin d*y) := by
    apply mul_left_cancel₀ h₀
    linear_combination o.twin d*h - x*he
  exact ⟨(v:A)*(o.twin d*y)-t*x,by linear_combination (v:A)*hx - x*ht⟩

theorem advance_mul (I:Ideal A) (k:ℕ) (d:A) (x:A) (h:x∈H) :
    d*x∈advance d I k H := by
  refine (Ray.step H I d k _).mpr ⟨x,h,0,I.zero_mem,?_⟩
  simp

theorem advance_level (I:Ideal A) (hn:N∣k) (hu:IsUnit (π d)) :
    Moves k d I (level π H) (level π (advance d I k H)) := by
  have hx : (k:ZMod N)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  intro z
  constructor
  · rintro ⟨hm,he⟩
    change π z=0 at he
    obtain ⟨x,hx₀,y,hy,rfl⟩ := (Ray.step _ _ _ _ _).mp hm
    rw [map_add,map_mul,map_mul,map_natCast,hx,zero_mul,add_zero] at he
    refine ⟨x,⟨hx₀,?_⟩,y,hy,rfl⟩
    change π x=0
    exact hu.mul_left_cancel (he.trans (mul_zero _).symm)
  rintro ⟨x,hx₀,y,hy,rfl⟩
  refine ⟨(Ray.step H I d k _).mpr ⟨x,hx₀.1,y,hy,rfl⟩,?_⟩
  change π (d*x+(k:A)*y)=0
  rw [map_add,map_mul,map_mul,map_natCast,hx,zero_mul,add_zero,show π x=0 from hx₀.2,mul_zero]

theorem Branch.advance [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    (b:Branch q H J) (o:Oriented A F) (hi:I≠0) (ha:a=Ideal.absNorm I)
    (hd:Generator I ((q*k)*a) d) (hh:∀x:A,(k:A)*x∈H) :
    Branch q (Ray.advance d I (q*k*a) H) (Ray.advance d I (q*k*a) J) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := (Ray.step _ _ _ _ _).mp hz
    exact (Ray.step H _ _ _ _).mpr ⟨x,b.le hx,y,hy,rfl⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := (Ray.step _ _ _ _ _).mp hz
    exact (Ray.step J _ _ _ _).mpr ⟨_,b.inc x hx,_,I.mul_mem_left (q:A) hy,by ring⟩
  obtain ⟨v,hv,hv',hv''⟩ := b.single
  refine ⟨d*v,advance_mul I (q*k*a) d v hv,?_,?_⟩
  · intro z hz he
    obtain ⟨x,hx,y,_,rfl⟩ := (Ray.step _ _ _ _ _).mp hz
    obtain ⟨t,ht⟩ := cancel_generator o hi ha hd
      (x:=v-(q:A)*x) (y:=(q:A)*y) (by linear_combination he)
    apply hv' (x+(k:A)*t) (H.add_mem hx (hh t))
    rw [Nat.cast_mul] at ht
    linear_combination ht
  intro z hz
  obtain ⟨v',hv₀,y,hy,rfl⟩ := (Ray.step _ _ _ _ _).mp hz
  obtain ⟨i,x,hx,rfl⟩ := hv'' v' hv₀
  have hy' : (k:A)*a*y∈Ray.advance d I (q*k*a) H := by
    obtain ⟨s,t,ht,he⟩ := hd.full y hy
    refine (Ray.step H _ _ _ _).mpr ⟨_,hh ((a:A)*s),_,I.mul_mem_left ((k:A)*a) ht,?_⟩
    rw [he]
    ring
  refine ⟨i,d*x+(k:A)*a*y,(Ray.advance d I (q*k*a) H).add_mem (advance_mul I (q*k*a) d x hx) hy',?_⟩
  push_cast
  ring

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! All faces use one primitive old vector y; choosing
different spanning vectors for different chains is unnecessary. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

variable {y w:A} {a:ℕ}

def ladder (H:AddSubgroup A) (y:A) (k:ℕ) : AddSubgroup A where
  carrier := {z | ∃i:ℤ,∃x∈H,z=(i:A)*y+(k:A)*x}
  add_mem' := by
    rintro z t ⟨i,x,hx,rfl⟩ ⟨j,u,hu,rfl⟩
    exact ⟨i+j,x+u,H.add_mem hx hu,by push_cast;ring⟩
  zero_mem' := ⟨0,0,H.zero_mem,by simp⟩
  neg_mem' := by
    rintro z ⟨i,x,hx,rfl⟩
    exact ⟨-i,-x,H.neg_mem hx,by push_cast;ring⟩

theorem ladder.le (hy:y∈H) (k:ℕ) : ladder H y k≤H := by
  rintro _ ⟨i,x,hx,rfl⟩
  rw [←zsmul_eq_mul,←nsmul_eq_mul]
  exact H.add_mem (H.zsmul_mem hy _) (H.nsmul_mem hx _)

theorem ladder.base (hy:y∈H) : ladder H y 1=H := by
  apply le_antisymm (ladder.le hy _)
  exact fun z hz=>⟨0,z,hz,by simp⟩

theorem ladder.first (H:AddSubgroup A) (y:A) (k:ℕ) : y∈ladder H y k :=
  ⟨1,0,H.zero_mem,by simp⟩

theorem ladder.contains (y:A) (k:ℕ) {x:A} (hx:x∈H) : (k:A)*x∈ladder H y k :=
  ⟨0,x,hx,by simp⟩

def Primitive (H:AddSubgroup A) (y:A) (k:ℕ) : Prop :=
  y∈H ∧ ∀q:ℕ,q.Prime→q∣k→∀x∈H,y≠(q:A)*x

theorem Primitive.restrict (hy:Primitive H y k) (ha:a∣k) : Primitive H y a :=
  ⟨hy.1,fun q hq h=>hy.2 q hq (dvd_trans h ha)⟩

theorem Primitive.basis (h:Runs H y w)
    (hp:0<AxisPair.det (o.i y) (o.i w)) (k:ℕ) : Primitive H y k := by
  refine ⟨h.first,?_⟩
  intro q hq _ x hx he
  obtain ⟨i,j,rfl⟩ := (h _).mp hx
  have hv : ((1-(q:ℤ)*i:ℤ):A)*y+((-(q:ℤ)*j:ℤ):A)*w=0 := by
    push_cast
    linear_combination he
  have hd : (q:ℤ) ∣ 1 := ⟨i,sub_eq_zero.mp (AxisPair.independent hp hv).1⟩
  exact hq.not_dvd_one (by exact_mod_cast hd)

theorem Primitive.step (h:Primitive H y (q*k)) (hq:q.Prime) :
    Branch q (ladder H y k) (ladder H y (q*k)) := by
  refine ⟨?_,?_,y,ladder.first _ _ _,?_,?_⟩
  · rintro _ ⟨i,x,hx,rfl⟩
    refine ⟨i,(q:A)*x,?_,by push_cast;ring⟩
    rw [←nsmul_eq_mul]
    exact H.nsmul_mem hx _
  · rintro _ ⟨i,x,hx,rfl⟩
    exact ⟨(q:ℤ)*i,x,hx,by push_cast;ring⟩
  · exact fun z hz=>h.2 q hq (dvd_mul_right q k) z (ladder.le h.1 _ hz)
  rintro _ ⟨i,x,hx,rfl⟩
  exact ⟨i,(k:A)*x,ladder.contains y _ hx,by rw [Nat.cast_mul,mul_assoc]⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
