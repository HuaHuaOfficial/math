import ReciprocalSums.CMForms.CMSplitPrime
import ReciprocalSums.CMForms.CMLargeIdeals
import ReciprocalSums.Descent.SplitPrimes.Slices

/-! A simultaneous split residue prescription, with
the large-prime threshold fixed before choosing a principal ideal. -/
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

variable {r D:ℕ} [Fact r.Prime]

theorem omit_one (D:ℕ) (hr:¬r∣k) :
    ∃ b:ℕ,k∣b ∧ ¬r∣b ∧ ∀s:ℕ,s.Prime→s≤D→s≠r→s∣b := by
  let T:Finset ℕ:=(Finset.range (D+1)).filter (fun s => s.Prime ∧ s≠r)
  refine ⟨k*∏s∈T,s,dvd_mul_right _ _,?_,?_⟩
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_prod]
    refine mul_ne_zero (mt (ZMod.natCast_eq_zero_iff k r).mp hr)
      (Finset.prod_ne_zero_iff.mpr ?_)
    intro s hs
    obtain ⟨_,hs,hne⟩:=Finset.mem_filter.mp hs
    intro hx
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out:r.Prime) hs).mp
      ((ZMod.natCast_eq_zero_iff s r).mp hx)).symm
  intro s hs hsd hn
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem (fun x:ℕ=>x)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs,hn⟩)

theorem line_coprime (P:Split A r) {y:(ZMod r)ˣ}
    (hl:P.l c=1) (hr:P.r c=(y:ZMod r)) : IsCoprime c (r:A) := by
  obtain ⟨d,hd,he⟩:=P.onto 1 ((y⁻¹:(ZMod r)ˣ):ZMod r)
  obtain ⟨b,hb⟩:=P.ker (1-d*c) (by rw [map_sub,map_one,map_mul,hd,hl];ring)
    (by rw [map_sub,map_one,map_mul,he,hr,Units.inv_mul,sub_self])
  refine ⟨d,b,?_⟩
  linear_combination -hb

theorem chart_crt (P:Split A r) (hr:¬r∣k) (D:ℕ) (y:(ZMod r)ˣ) :
    ∃c z:A,c≠0 ∧ c=1+(k:A)*z ∧ P.l c=1 ∧ P.r c=(y:ZMod r) ∧ Avoid c D := by
  obtain ⟨b,hk,hb,hs⟩:=omit_one D hr
  have hb₀ : (b:ZMod r)≠0:=mt (ZMod.natCast_eq_zero_iff b r).mp hb
  obtain ⟨u,hu,hv⟩:=P.onto 0 (((y:ZMod r)-1)/(b:ZMod r))
  let c:A:=1+(b:A)*u
  have hl:P.l c=1:=by simp [c,hu]
  have hl':P.r c=(y:ZMod r):=by
    unfold c
    rw [map_add,map_one,map_mul,hv,map_natCast,mul_div_cancel₀ _ hb₀]
    ring
  obtain ⟨a,ha⟩:=hk
  refine ⟨c,(a:A)*u,?_,?_,hl,hl',?_⟩
  · intro h
    rw [h,map_zero] at hl
    exact zero_ne_one hl
  · unfold c
    rw [ha,Nat.cast_mul,mul_assoc]
  intro s hss hsd
  by_cases he:s=r
  · subst s
    exact line_coprime P hl hl'
  obtain ⟨v,hv⟩:=hs s hss hsd he
  refine ⟨1,-((v:A)*u),?_⟩
  unfold c
  rw [hv,Nat.cast_mul]
  ring

variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
  [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]

omit [Fact r.Prime] in
theorem realize_all (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k): ∃ D:ℕ, Ready ιc o χ k D := by
  obtain ⟨D,_,ht,_,hh⟩:=all_split h B hp hχ hk
  refine ⟨D,ready_of_split hk ht ?_⟩
  intro s _ hd φ
  obtain ⟨g,_,hg⟩:=hh s hd φ
  rcases hg with h|h
  · exact ⟨g,h⟩
  exact ⟨g⁻¹,h⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Passing from one principal ideal to actual
pair coordinates; no pointwise choices of automorphisms. -/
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

variable {U V:AddSubgroup A} {w:cutGroup χ}

theorem scale_reduce (he:∀x:A,c*x∈U ↔ x∈V) :
    reduce (Ideal.span {c}) ⊤ U=scale c V := by
  unfold reduce
  rw [Ideal.mul_top]
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton.mp hy
    exact ⟨y,(he y).mp hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨(he y).mpr hy,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩

theorem move_inverse [Nontrivial A] (hh:Hits ιc o t w (Ideal.span {c}))
    (hc:c≠0) (hf:∀x:A,(t:A)*x∈U) (he:∀x:A,c*x∈U ↔ x∈V) :
    w.val (coordJ ιc o U)=coordJ ιc o V := by
  have hm:Full t ⊤ U := ⟨fun x _=>(show x∈(⊤:Ideal A) from Submodule.mem_top),fun x _=>hf x⟩
  rw [hh ⊤ top_ne_bot U hm,scale_reduce he]
  have hj:scale (1:A) (scale c V)=scale c V:=by ext x;simp [scale]
  unfold coordJ
  rw [invJ_eq o one_ne_zero hc hj]

theorem level_scalar (π:A→+*ZMod N) (hn:N∣k) : π (k:A)=0 := by
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact hn

theorem move_pair [Nontrivial A] (π:A→+*ZMod N)
    (hh:Hits ιc o t w (Ideal.span {c})) (hc:c≠0)
    (hn:N∣t) (hp:π c=1) (hf:∀x:A,(t:A)*x∈U)
    (he:∀x:A,c*x∈U ↔ x∈V) :
    w.val.toRingHom ∘ liftJ ιc (point π o U)=liftJ ιc (point π o V) := by
  have hf':∀x:A,(t:A)*x∈level π U := by
    intro x
    exact ⟨hf x,show π ((t:A)*x)=0 by rw [map_mul,level_scalar π hn,zero_mul]⟩
  have he':∀x:A,c*x∈level π U ↔ x∈level π V := by
    intro x
    change (c*x∈U ∧ π (c*x)=0) ↔ x∈V ∧ π x=0
    rw [he x,map_mul,hp,one_mul]
  funext j
  fin_cases j
  · exact move_inverse hh hc hf he
  exact move_inverse hh hc hf' he'

theorem unchanged (hz:c=1+(k:A)*u) (hf:∀x:A,(k:A)*x∈H) (x:A) :
    c*x∈H ↔ x∈H := by
  rw [hz,add_mul,one_mul,mul_assoc]
  exact H.add_mem_cancel_right (hf (u*x))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! The entire split vertical orbit at once, including
even and shared level markers. The same field element acts on all rows. -/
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
variable {r:ℕ} [Fact r.Prime]

omit [Fact r.Prime] in
theorem multiply_tail (r:ℕ) (hf:∀x:A,(k:A)*x∈H) (x:A) :
    ((k*r:ℕ):A)*x∈H := by rw [Nat.cast_mul,mul_assoc];exact hf _

theorem vertical_tail (P:Split A r) (t:ZMod r) (hf:∀x:A,(k:A)*x∈H) (x:A) :
    ((k*r:ℕ):A)*x∈Hilbert.slice P H (some t) := by
  rw [Hilbert.slice_mem,Hilbert.form_some]
  exact ⟨multiply_tail r hf x,by simp⟩

theorem vertical_preimage (P:Split A r) (t y:ZMod r) (he:c=1+(k:A)*u)
    (hl:P.l c=1) (hr:P.r c=y) (hf:∀x:A,(k:A)*x∈H) (x:A) :
    c*x∈Hilbert.slice P H (some t) ↔ x∈Hilbert.slice P H (some (y*t)) := by
  rw [Hilbert.slice_mem,Hilbert.slice_mem,Hilbert.form_some,Hilbert.form_some,
    unchanged he hf,map_mul,map_mul,hl,hr,one_mul,mul_comm y t,mul_assoc]

def Turn (ιc:AA→+*ℂ) (o:Oriented A f) (P:Split A r) (k:ℕ) (w:cutGroup χ)
    (y:(ZMod r)ˣ) : Prop :=
  ∀H:AddSubgroup A,(∀x:A,(k:A)*x∈H) →
    w.val (coordJ ιc o H)=coordJ ιc o H ∧ ∀t:ZMod r,
      w.val (coordJ ιc o (Hilbert.slice P H (some t)))=
        coordJ ιc o (Hilbert.slice P H (some ((y:ZMod r)*t)))

section
variable {w:cutGroup χ} {y:(ZMod r)ˣ} {P:Split A r}
theorem Turn.both (ht:Turn ιc o P k w y) (π:A→+*ZMod N) (hn:N∣k)
    (hf:∀x:A,(k:A)*x∈H) :
    w.val.toRingHom ∘ liftJ ιc (point π o H)=liftJ ιc (point π o H) ∧
    ∀t:ZMod r,w.val.toRingHom ∘ liftJ ιc (point π o (Hilbert.slice P H (some t)))=
      liftJ ιc (point π o (Hilbert.slice P H (some ((y:ZMod r)*t)))) := by
  have hf' : ∀x:A,(k:A)*x∈level π H :=
    fun x=>⟨hf x,show π ((k:A)*x)=0 by rw [map_mul,level_scalar π hn,zero_mul]⟩
  obtain ⟨a,b⟩:=ht H hf
  obtain ⟨u,v⟩:=ht _ hf'
  constructor
  · funext j
    fin_cases j
    · exact a
    exact u
  intro t
  have eq (s:ZMod r) :level π (Hilbert.slice P H (some s))=
      Hilbert.slice P (level π H) (some s) := by
    ext x
    change ((x∈H ∧ Hilbert.form P (some s) x=0) ∧ π x=0) ↔
      (x∈H ∧ π x=0) ∧ Hilbert.form P (some s) x=0
    exact and_right_comm
  funext j
  fin_cases j
  · exact b t
  change w.val (coordJ ιc o (level π (Hilbert.slice P H (some t))))=
    coordJ ιc o (level π (Hilbert.slice P H (some ((y:ZMod r)*t))))
  rw [eq,eq]
  exact v t

end

variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem turn_j (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Split A r)
    (hk:0<k) (hr:¬r∣k) (y:(ZMod r)ˣ) :
    ∃w:cutGroup χ,Turn ιc o P k w y := by
  obtain ⟨L,a,b,h,⟨B⟩⟩:=principal_frame o S ho ιc
  obtain ⟨D,hh⟩:=realize_all h B (Nat.odd_iff.mpr (by omega)) hχ
    (Nat.mul_pos hk (Fact.out:r.Prime).pos)
  obtain ⟨c,u,hc,he,hl,hv,hh'⟩:=chart_crt P hr D y
  obtain ⟨w,hw⟩:=principal hh hc hh'
  refine ⟨w,?_⟩
  intro H hf
  refine ⟨move_inverse hw hc (multiply_tail r hf) (unchanged he hf),?_⟩
  exact fun t=>move_inverse hw hc (vertical_tail P t hf)
    (vertical_preimage P t y he hl hv hf)

section
theorem turn_all (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Split A r)
    (hk:0<k) (hn:N∣k) (hr:¬r∣k) (y:(ZMod r)ˣ) :
    ∃g:cutGroup χ,∀H:AddSubgroup A,(∀x:A,(k:A)*x∈H)→∀(M:Model)(m:ℚ),
      act m g.val (read ιc M m (point π o H))=read ιc M m (point π o H) ∧ ∀t:ZMod r,
      act m g.val (read ιc M m (point π o (Hilbert.slice P H (some t))))=
        read ιc M m (point π o (Hilbert.slice P H (some ((y:ZMod r)*t)))) := by
  obtain ⟨w,hw⟩:=turn_j o S ho hχ ιc P hk hr y
  refine ⟨w,?_⟩
  intro H hf M m
  obtain ⟨h,h'⟩:=hw.both π hn hf
  exact ⟨move_value M m h,fun t=>move_value M m (h' t)⟩
end

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
