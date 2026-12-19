import ReciprocalSums.CMForms.CMJoint

/-! Simultaneous shift of an old lattice and all
its new vertical slices, tested at both level-N ends. -/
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

variable [Fact r.Prime]

def Signal (ιc:AA→+*ℂ) (o:Oriented A f) (P:Split A r) (g:GI)
    (v:(ZMod r)ˣ) (U V:AddSubgroup A) : Prop :=
  g (coordJ ιc o U)=coordJ ιc o V ∧ ∀s:ZMod r,
    g (coordJ ιc o (Hilbert.slice P U (some s)))=
      coordJ ιc o (Hilbert.slice P V (some ((v:ZMod r)*s)))

def Double (ιc:AA→+*ℂ) (o:Oriented A f) (π:A→+*ZMod N) (P:Split A r)
    (g:GI) (v:(ZMod r)ˣ) (U V:AddSubgroup A) : Prop :=
  Signal ιc o P g v U V ∧ Signal ιc o P g v (level π U) (level π V)

theorem Double.jj (h:Double ιc o π P₀ g t₀ U V) :
    g.toRingHom ∘ liftJ ιc (point π o U) = liftJ ιc (point π o V) ∧
      ∀s:ZMod r, g.toRingHom ∘ liftJ ιc (point π o (Hilbert.slice P₀ U (some s)))=
        liftJ ιc (point π o (Hilbert.slice P₀ V (some ((t₀:ZMod r)*s)))) := by
  constructor
  · funext z
    fin_cases z
    · exact h.1.1
    exact h.2.1
  intro s
  have eq (W:AddSubgroup A) (s:ZMod r) :
      level π (Hilbert.slice P₀ W (some s))=Hilbert.slice P₀ (level π W) (some s) := by
    ext x
    change ((x∈W ∧ Hilbert.form P₀ (some s) x=0) ∧ π x=0) ↔ (x∈W ∧ π x=0) ∧ Hilbert.form P₀ (some s) x=0
    exact and_right_comm
  funext z
  fin_cases z
  · exact h.1.2 s
  change g (coordJ ιc o (level π (Hilbert.slice P₀ U (some s))))=
    coordJ ιc o (level π (Hilbert.slice P₀ V (some ((t₀:ZMod r)*s))))
  rw [eq,eq]
  exact h.2.2 s

theorem Double.read (h:Double ιc o π P₀ g t₀ U V) (M:Model) (m:ℚ) :
    act m g (AxisPair.read ιc M m (point π o U))=AxisPair.read ιc M m (point π o V) ∧
      ∀s:ZMod r,act m g (AxisPair.read ιc M m (point π o (Hilbert.slice P₀ U (some s))))=
        AxisPair.read ιc M m (point π o (Hilbert.slice P₀ V (some ((t₀:ZMod r)*s)))) :=
  ⟨move_value M m h.jj.1,fun s=>move_value M m (h.jj.2 s)⟩

omit [Fact r.Prime] in
theorem move_base [Fact p.Prime] (T:R.Factor k) (r₀:R.PlaceAt J)
    (hc:o.i c=r₀.scale*T.c) (ht:∀x:A,(k:A)*x∈U) (hm:Moves k c J U H)
    (hx:x≠0) (hy:y≠0) (hv:scale x H=scale y V) :
    g (coordJ ιc o U)=coordJ ιc o V := by
  obtain ⟨z,hz,he⟩:=transport_ideal T r₀ hc ht hm
  change ιc z=invJ o U at hz
  change ιc (g z)=invJ o H at he
  rw [invJ_eq o hx hy hv] at he
  unfold coordJ
  rw [←hz,←he,Function.leftInverse_invFun ιc.injective z,
    Function.leftInverse_invFun ιc.injective (g z)]

theorem signal_of [Fact p.Prime] (P:Split A r) (T:R.Factor k) (r₀:R.PlaceAt J)
    (hc:o.i c=r₀.scale*T.c) (hr:r∣k) (hl:IsUnit (P.l c)) (hd:P.l c=(d₀:ZMod r)*P.r c)
    (ht:∀x:A,(k:A)*x∈U) (hm:Moves k c J U H)
    (hx:x≠0) (hy:y≠0) (hl₀:IsUnit (P.l x)) (hw:P.l x=(t₀:ZMod r)*P.r x)
    (h₁:P.l y=1) (h₂:P.r y=1) (hv:scale x H=scale y V) :
    Signal ιc o P g (t₀*d₀) U V := by
  refine ⟨move_base T r₀ hc ht hm hx hy hv,?_⟩
  intro s
  have hf : ∀a:A,(k:A)*a∈Hilbert.slice P U (some s) := by
    intro a
    rw [Hilbert.slice_mem,Hilbert.form_some]
    exact ⟨ht a,by simp only [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hr,
      zero_mul,mul_zero,sub_self]⟩
  rw [Units.val_mul,mul_assoc]
  exact move_base T r₀ hc hf (reslice P hr hl hd hm s) hx hy
    (scale_slice P hl₀ hw h₁ h₂ hv _)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Carry conductor one and every dyadic layer using
one CM multiplier and a single lift at both endpoints. -/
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

structure Side (P:Split A r) (x y:A) (w:(ZMod r)ˣ) : Prop where
  nx : x≠0
  ny : y≠0
  lx : IsUnit (P.l x)
  rx : IsUnit (P.r x)
  ex : P.l x=(w:ZMod r)*P.r x
  ly : P.l y=1
  ry : P.r y=1

theorem Side.shift (h:Side P₀ x y t₀)
    (he:Ideal.span {x}*I=Ideal.span {y}*J) : Shift P₀ I J t₀ :=
  ⟨x,y,he,h.lx,h.rx,by rw [h.ly];exact isUnit_one,by rw [h.ry];exact isUnit_one,
    by rw [h.ry,h.ly,h.ex,mul_one]⟩

structure Axis (D:Fibre e o n) (x y:A) : Prop where
  lx : IsUnit (D.l x)
  rx : IsUnit (D.r x)
  ly : D.l y=1
  ry : D.r y=1

def Axis.phase (h:Axis D x y) : Tate.U n := h.lx.unit*h.rx.unit⁻¹

theorem Axis.child (h:Axis D x y) (hj:t≤n) (E:Fibre e o t) : Axis E x y := by
  let f:=ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right hj 2)) (ZMod (2^(t+2)))
  have hl (a:A) : f (D.l a)=E.l a := by
    rw [D.left_eq,E.left_eq];exact red_compat (Nat.add_le_add_right hj 2) _
  have hr (a:A) : f (D.r a)=E.r a := by
    rw [D.right_eq,E.right_eq];exact red_compat (Nat.add_le_add_right hj 2) _
  exact ⟨hl x ▸ h.lx.map f,hr x ▸ h.rx.map f,
    by rw [←hl,h.ly,map_one],by rw [←hr,h.ry,map_one]⟩

theorem Axis.compare (h:Axis D x y) (he:Ideal.span {x}*I=Ideal.span {y}*J)
    (u:Tate.U n) : scale x (D.orbit I u)=scale y (D.orbit J (h.phase*u)) := by
  rw [Axis.phase,mul_right_comm h.lx.unit]
  exact D.transport h.lx h.rx h.ly h.ry he u

theorem ideal_map (gen:Generator J k c) (hi:(k:A)∈I) :
    Moves k c J I.toAddSubgroup (J*I).toAddSubgroup := by
  intro a
  constructor
  · exact gen.product a
  rintro ⟨z,hz,b,hb,rfl⟩
  exact (J*I).add_mem (Ideal.mul_mem_mul gen.mem hz)
    (by rw [mul_comm (k:A) b];exact Ideal.mul_mem_mul hb hi)

theorem scaled_ideal (he:Ideal.span {x}*I=Ideal.span {y}*J) :
    scale x I.toAddSubgroup=scale y J.toAddSubgroup := by
  ext a
  change (∃z∈I,x*z=a) ↔ ∃z∈J,y*z=a
  rw [←Ideal.mem_span_singleton_mul,←Ideal.mem_span_singleton_mul,he]

theorem with_level (π:A→+*ZMod N) (hi:Clean I N) :
    level π I.toAddSubgroup=(I*RingHom.ker π).toAddSubgroup := by
  rw [hi.ker_inf]
  rfl

theorem orbit_level (π:A→+*ZMod N) (D:Fibre e o n) (hi:Clean I N) (u:Tate.U n) :
    level π (D.orbit I u)=D.orbit (I*RingHom.ker π) u := by
  rw [hi.ker_inf];exact D.toSplit.same_line π _

variable [Fact p.Prime] {I₁:Ideal A}
structure Gear (P:Split A r) (T:R.Factor k) (r₀:R.PlaceAt J)
    (c:A) (d₀:(ZMod r)ˣ) : Prop where
  coord : o.i c=r₀.scale*T.c
  gen : Generator J k c
  divides : r∣k
  left : IsUnit (P.l c)
  ratio : P.l c=(d₀:ZMod r)*P.r c

variable {T:R.Factor k} {r₀:R.PlaceAt J}

variable [Fact r.Prime]

theorem Gear.simple (hG:Gear P₀ T r₀ c d₀) (hS:Side P₀ x y t₀)
    (he:Ideal.span {x}*(J*I)=Ideal.span {y}*I₁) (hi:(k:A)∈I) :
    Signal ιc o P₀ g (t₀*d₀) I.toAddSubgroup I₁.toAddSubgroup :=
  signal_of P₀ T r₀ hG.coord hG.divides hG.left hG.ratio (fun a=>I.mul_mem_right a hi)
    (ideal_map hG.gen hi) hS.nx hS.ny hS.lx hS.ex hS.ly hS.ry (scaled_ideal he)

theorem Gear.dyadic (hG:Gear P₀ T r₀ c d₀) (hS:Side P₀ x y t₀)
    (hD:Axis D x y) (hd:2^(n+2)∣k) (hl:IsUnit (D.l c))
    (hw:D.l c=(l:ZMod (2^(n+2)))*D.r c)
    (he:Ideal.span {x}*(J*I)=Ideal.span {y}*I₁) (hi:(k:A)∈I) (u:Tate.U n) :
    Signal ιc o P₀ g (t₀*d₀) (D.orbit I u) (D.orbit I₁ (hD.phase*(l*u))) := by
  have hH (z:A) : (k:A)*z∈D.orbit I u := by
    apply (D.mem_left _ _).mpr
    exact ⟨I.mul_mem_right z hi,by simp only [map_mul,map_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,mul_zero]⟩
  exact signal_of P₀ T r₀ hG.coord hG.divides hG.left hG.ratio hH
    (hG.gen.orbit D hd hl hw hi u) hS.nx hS.ny hS.lx hS.ex hS.ly hS.ry (hD.compare he _)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! The same multiplier acts on the conductor-one
row and the entire dyadic disk, including both marked levels. -/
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

variable [Fact p.Prime] {I₁:Ideal A} {T:R.Factor k} {r₀:R.PlaceAt J}

variable [Fact r.Prime]

theorem Gear.row (hG:Gear P₀ T r₀ c d₀) (hS:Side P₀ x y t₀)
    (he:Ideal.span {x}*(J*I)=Ideal.span {y}*I₁) (hi:(k:A)∈I)
    (hi':(k:A)∈I*RingHom.ker π) (hI:Clean I N) (hI₁:Clean I₁ N) :
    Double ιc o π P₀ g (t₀*d₀) I.toAddSubgroup I₁.toAddSubgroup := by
  refine ⟨hG.simple hS he hi,?_⟩
  rw [with_level π hI,with_level π hI₁]
  exact hG.simple hS (by rw [←mul_assoc J I,←mul_assoc,he,mul_assoc]) hi'

theorem Gear.disk (hG:Gear P₀ T r₀ c d₀) (hS:Side P₀ x y t₀)
    (hD:Axis D x y) (hd:2^(n+2)∣k) (hl:IsUnit (D.l c))
    (hw:D.l c=(l:ZMod (2^(n+2)))*D.r c)
    (he:Ideal.span {x}*(J*I)=Ideal.span {y}*I₁) (hi:(k:A)∈I)
    (hi':(k:A)∈I*RingHom.ker π) (hI:Clean I N) (hI₁:Clean I₁ N) (u:Tate.U n) :
    Double ιc o π P₀ g (t₀*d₀) (D.orbit I u) (D.orbit I₁ (hD.phase*(l*u))) := by
  refine ⟨hG.dyadic hS hD hd hl hw he hi u,?_⟩
  rw [orbit_level π D hI,orbit_level π D hI₁]
  exact hG.dyadic hS hD hd hl hw (by rw [←mul_assoc J I,←mul_assoc,he,mul_assoc]) hi' u

variable [IsDedekindDomain A]
omit [Fact p.Prime] in
theorem joint (P:Split A r) (D:Fibre e o n) {U V:(Ideal A)⁰}
    (hi:Clean U.val 2) (hj:Clean V.val 2) (hi':Clean U.val r) (hj':Clean V.val r)
    (h:ClassGroup.mk0 U=ClassGroup.mk0 V) :
    ∃ (x y:A) (w:(ZMod r)ˣ), Axis D x y ∧ Side P x y w ∧
      Ideal.span {x}*U.val=Ideal.span {y}*V.val := by
  obtain ⟨x,y,h₁,h₂,h₃,h₄,u,v,w,z,he⟩:=clear_joint P D hi hj hi' hj' h
  obtain ⟨t,ht⟩:=ratio_exists u v
  refine ⟨x,y,t,⟨h₁,h₂,h₃,h₄⟩,⟨?_,?_,u,v,ht,w,z⟩,he⟩
  · intro h;exact u.ne_zero (by rw [h,map_zero])
  intro h;rw [h,map_zero] at w;exact zero_ne_one w

def rowPerm (j:ClassGroup A) (w:ClassGroup A→Tate.U n) : Equiv.Perm (Disk A n) where
  toFun d:=(j*d.1,w d.1*d.2)
  invFun d:=(j⁻¹*d.1,(w (j⁻¹*d.1))⁻¹*d.2)
  left_inv d:=by simp
  right_inv d:=by simp

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! One scalar acts simultaneously on the class row
and all dyadic layers. The formula is for the original Galois element,
not a change of representatives in an abstract group. -/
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

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fact r.Prime]

theorem shift_all (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (n:ℕ) (P:Split A r)
    (Z:Reps A N q) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hz:∀i,Clean (Z.rep i).val r) {a:ClassGroup A→ℤ_[2]}
    (ha:Labels (e:=e) (o:=o) Z a) (g:cutGroup χ) :
    ∃ (j:ClassGroup A) (b:ℤ_[2]) (d:(ZMod r)ˣ) (w:ClassGroup A→(ZMod r)ˣ),
      (∀i, Shift P ((Z.rep j).val*(Z.rep i).val) (Z.rep (j*i)).val (w i)) ∧
      (∀i, Double ιc o π P g.val (w i*d) (Z.rep i).val.toAddSubgroup
        (Z.rep (j*i)).val.toAddSubgroup) ∧
      ∀t≤n,∀D:Fibre e o t,∃τ:Equiv.Perm (Disk A t),∀v:Disk A t,
        (τ v).1=j*v.1 ∧ coord a (τ v)=coord a v + red t b ∧
        Double ιc o π P g.val (w v.1*d) (D.orbit (Z.rep v.1).val v.2)
          (D.orbit (Z.rep (τ v).1).val (τ v).2) := by
  obtain ⟨L,a₀,b₀,h,⟨B⟩⟩:=principal_frame o S ho ιc
  have hp:Odd p:=Nat.odd_iff.mpr (by omega)
  obtain ⟨R⟩:=motion h B hp hχ g
  obtain ⟨j,⟨s⟩⟩:=R.normalize_at Z
  obtain ⟨k,hk,hk',hi⟩:=same_modulus π Z n
  have h₀:0<r:=(Fact.out:r.Prime).pos
  obtain ⟨T⟩:=R.factor (Nat.mul_pos hk h₀)
  obtain ⟨c,hc,gen⟩:=s.generator T
  obtain ⟨d,hl,hr⟩:=generator_ratio P gen (dvd_mul_left _ _) (hz j)
  have gear:Gear P T s c d:=⟨hc,gen,dvd_mul_left _ _,hl,hr⟩
  have hI (i:ClassGroup A) : ((k*r:ℕ):A)∈(Z.rep i).val ∧
      ((k*r:ℕ):A)∈(Z.rep i).val*RingHom.ker π := by
    rw [Nat.cast_mul]
    exact ⟨(Z.rep i).val.mul_mem_right _ (hi i).1,Ideal.mul_mem_right _ _ (hi i).2⟩
  have hj:Clean (Z.rep j).val 2:=(Z.hN j).smaller hd
  have hk₂:2^(n+2)∣k*r:=dvd_mul_of_dvd_left hk' _
  obtain ⟨D₀⟩:=fibre_exists o e hd n
  have hh (i:ClassGroup A) : ClassGroup.mk0 (Z.rep j*Z.rep i)=ClassGroup.mk0 (Z.rep (j*i)) := by
    rw [map_mul,Z.at_class,Z.at_class,Z.at_class]
  choose x y w hD hs he using fun i:ClassGroup A=>joint P D₀
    (U:=Z.rep j*Z.rep i) (V:=Z.rep (j*i)) (hj.mul_left ((Z.hN i).smaller hd))
    ((Z.hN (j*i)).smaller hd) ((hz j).mul_left (hz i)) (hz (j*i)) (hh i)
  obtain ⟨u₀,hl₀,hu₀⟩:=gen.axes D₀ hj hk₂
  have hr₀ : IsUnit (D₀.r c):=by rw [hu₀] at hl₀;exact isUnit_of_mul_isUnit_right hl₀
  obtain ⟨b,hb,_⟩:=D₀.principal_digit hu₀ hr₀
  refine ⟨j,a j-b,d,w,fun i=>(hs i).shift (he i),?_,?_⟩
  · exact fun i=>gear.row (hs i) (he i) (hI i).1 (hI i).2 (Z.hN i) (Z.hN (j*i))
  intro t ht D
  have ht₂:2^(t+2)∣k*r:=dvd_trans (pow_dvd_pow 2 (Nat.add_le_add_right ht _)) hk₂
  obtain ⟨l,hl,hw⟩:=gen.axes D hj ht₂
  have hr : IsUnit (D.r c):=by rw [hw] at hl;exact isUnit_of_mul_isUnit_right hl
  obtain ⟨b',hb',he'⟩:=D.principal_digit hw hr
  have hm : red t b=Dyadic.digit t l:=by rw [hb.unique hb' hu,he']
  let hd' (i:ClassGroup A):Axis D (x i) (y i):=(hD i).child ht D
  refine ⟨rowPerm j (fun i=>(hd' i).phase*l),?_⟩
  rintro ⟨i,u⟩
  refine ⟨rfl,?_,?_⟩
  · have hv:=D.label_scale hu (hj.mul_left ((Z.hN i).smaller hd)) ((Z.hN (j*i)).smaller hd)
      ((ha j).mul (ha i)) (ha (j*i)) (hs i).ny ((hd' i).compare (he i) (l*u))
    change red t (a (j*i))-Dyadic.digit t ((hd' i).phase*l*u) =
      red t (a i)-Dyadic.digit t u + red t (a j-b)
    rw [mul_assoc,←hv,map_add,map_sub,Dyadic.digit_mul,hm]
    abel
  change Double ιc o π P g.val (w i*d) (D.orbit (Z.rep i).val u)
    (D.orbit (Z.rep (j*i)).val ((hd' i).phase*l*u))
  rw [mul_assoc (hd' i).phase]
  exact gear.disk (hs i) (hd' i) ht₂ hl hw (he i) (hI i).1 (hI i).2 (Z.hN i) (Z.hN (j*i)) u

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
