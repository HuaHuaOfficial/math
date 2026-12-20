import ReciprocalSums.CMForms.CMSplitRow
import ReciprocalSums.KummerTheory.Fixed

/-! Prime-to-ℓ grids give inertia triviality for every
actual CM sublattice with an ℓ-prime scalar bound. No exceptional set
depends on a later split prime or on a dyadic level. -/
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

open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM.RealSlope
variable [Fact p.Prime]

omit [Fact p.Prime] in
theorem same_table {w:cutGroup χ}
    (he:w.val B.μ=B.μ)
    (e':(ιc.comp w.val.toRingHom) B.μ=WP.lam L a b) (u:grid L)
    (hu:onPoints w.val.toRingHom (m:=B.μ) (n:=B.μ) he (B.D.table ιc B.eq u)=B.D.table ιc B.eq u) :
    B.D.table ιc B.eq u=B.D.table (ιc.comp w.val.toRingHom) e' u := by
  have h' (P:Points B.μ) : onPoints ιc B.eq
      (onPoints w.val.toRingHom (m:=B.μ) (n:=B.μ) he P)=
      onPoints (ιc.comp w.val.toRingHom) e' P := by cases P <;>rfl
  apply onPoints_injective (ιc.comp w.val.toRingHom) e'
  rw [←h',hu,B.D.square,B.D.square]

theorem stationary (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) (hk:0<k)
    (he:w.val B.μ=B.μ)
    (hfix:∀P:Points B.μ,k • P=0 → onPoints w.val.toRingHom (m:=B.μ) (n:=B.μ) he P=P)
    (H:AddSubgroup A) (hh:∀x:A,(k:A)*x∈H) :
    w.val (coordJ ιc o H)=coordJ ιc o H := by
  let η:=ιc.comp w.val.toRingHom
  have e' : η B.μ=WP.lam L a b:=(congrArg ιc he).trans B.eq
  obtain ⟨hm,move⟩:=integral_action o B.D B.eq B.D e' h.stable hp (cut_scale o hχ w ιc)
  let R:Motion h B η:=⟨L,a,b,B.D,e',h.one,hm,1,by decide,fun z hz=>by rwa [one_smul],move⟩
  let S:R.PlaceAt ⊤:=⟨1,one_ne_zero,by
    intro z
    change z∈L.lattice ↔ ∃x∈(⊤:Ideal A),o.i x=1*z
    simpa only [one_mul,Submodule.mem_top,true_and] using (h z)⟩
  let T:R.Factor (k*1):=⟨1,h.one,by simpa using hk,by
    intro u hu
    rw [mul_one] at hu
    refine ⟨u,(mul_one _).symm,?_⟩
    exact same_table (B:=B) he e' u (hfix _ ((B.D.order ιc B.eq u k).mpr hu))⟩
  have hf:Full k ⊤ H:=⟨fun x _=>show x∈(⊤:Ideal A) from Submodule.mem_top,fun x _=>hh x⟩
  have gen:Generator (⊤:Ideal A) (k*1) 1:=simple Submodule.mem_top
    (w:=(0:A)) (by rw [mul_zero,add_zero])
  obtain ⟨hx,hy⟩:=moved (k:=k) (t:=1) T S
    (show o.i 1=S.scale*T.c from (map_one _).trans (one_mul 1).symm) gen
    (Submodule.mem_top : (↑(1:ℕ):A)∈(⊤:Ideal A)) hf
  rw [simple_image (d:=1) (P:=⊤) (w:=0) Submodule.mem_top (by rw [mul_zero,add_zero]) hf,
    reduce,Ideal.top_mul,inf_eq_left.mpr hf.1] at hy
  exact ιc.injective (hy.trans hx.symm)

variable {ℓ:ℕ} {K:Type} [Field K] [CharP K ℓ] {ρ:ZI→+*K}

theorem stationary_odd [Fact ℓ.Prime]
    (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ)
    (hℓ:2<ℓ) (hc:ReciprocalSums.EllipticCurves.CM.Clean ρ B.μ)
    (hw:Inertia ρ w.val) (he:w.val B.μ=B.μ)
    (hk:0<k) (hv:¬ℓ∣k) (H:AddSubgroup A) (hh:∀x:A,(k:A)*x∈H) :
    w.val (coordJ ιc o H)=coordJ ιc o H :=
  stationary h B hp hχ w hk he (fun _ ht=>fixed_old hℓ hc hw he hv ht) H hh

theorem stationary_large (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) :
    ∃ D:ℕ,2≤D ∧ ∀ ℓ:ℕ,D<ℓ→∀(K:Type)[Field K][CharP K ℓ](ρ:ZI→+*K),
      ∀w:cutGroup χ,Inertia ρ w.val→∀k:ℕ,0<k→¬ℓ∣k→∀H:AddSubgroup A,
      (∀x:A,(k:A)*x∈H)→w.val (coordJ ιc o H)=coordJ ιc o H := by
  obtain ⟨D,hd,hD⟩:=initial_uniform {B.μ}
  refine ⟨D,hd,?_⟩
  intro ℓ hℓ K _ _ ρ w hw k hk hv H hh
  obtain ⟨he,hf⟩:=(hD ℓ hℓ K ρ B.μ (Finset.mem_singleton_self _) B.nz B.no).2 w.val hw
  exact stationary h B hp hχ w hk he (hf _ hv) H hh

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! The multiplier of a principal target is already
1 modulo 2 because the two dyadic axes are split. Reading the
abscissae at the two marked points then fixes λ itself. -/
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

open PeriodPair

theorem identity_two (P:Split A 2) (gen:Generator (⊤:Ideal A) 2 c) :
    ∃t:A,c=1+2*t := by
  obtain ⟨u,v,_,he⟩:=gen.full 1 Submodule.mem_top
  have h₀ (l:A→+*ZMod 2) : l (c-1)=0 := by
    have h₁:=congrArg l he
    rw [map_one,map_add,map_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero] at h₁
    rw [map_sub,map_one]
    have hh:l c≠0 := fun h => one_ne_zero (h₁.trans (by rw [h,zero_mul]))
    have ha : ∀t:ZMod 2,t≠0 → t-1=0 := by decide
    exact ha _ hh
  obtain ⟨t,ht⟩:=P.ker (c-1) (h₀ P.l) (h₀ P.r)
  rw [Nat.cast_ofNat] at ht
  exact ⟨t,by linear_combination ht⟩

theorem scales_back (s:R.PlaceAt ⊤) (z:ℂ) :
    s.scale*z∈L.lattice ↔ z∈R.P.lattice := by
  rw [h _,s.cover]
  simp only [Submodule.mem_top,true_and]

theorem drop_mark (s:R.PlaceAt ⊤) (T:R.Factor 2) (P:Split A 2)
    {z:ℂ} (hz:z∉L.lattice) (ht:z+z∈L.lattice) {t:AA} (hx:ιc t=WP.x L a b z) :
    (ιc (g t))*(℘[R.P] R.y - ℘[R.P] R.x)+℘[R.P] R.x=s.scale^2*℘[L] z := by
  have h₂ : (2:ℕ) • z∈L.lattice := by rwa [two_smul]
  let u:grid L:=⟨z,2,by decide,h₂⟩
  obtain ⟨v,hv,hv'⟩:=T.read u h₂
  obtain ⟨c,he,hc⟩:=s.generator T
  obtain ⟨d,hd⟩:=identity_two P hc
  have hv₀ : (v:ℂ)∉R.P.lattice := by
    intro h₀
    exact hz ((B.D.zero ιc B.eq u).mp (hv'.trans
      ((R.E.zero (ιc.comp g.toRingHom) R.e v).mpr h₀)))
  have hx₀ : t=(B.D.table ιc B.eq u).xRep 0 := ιc.injective
    (hx.trans (B.D.abscissa ιc B.eq u hz).symm)
  have hx₁ : ιc (g t)=WP.x R.P R.x R.y v := by
    rw [hx₀,hv']
    exact R.E.abscissa (ιc.comp g.toRingHom) R.e v hv₀
  have hm : s.scale*(v:ℂ)-z∈L.lattice := by
    convert h.stable d _ ht using 1
    change (v:ℂ)=z*T.c at hv
    rw [hv,mul_left_comm,←he,hd,map_add,map_mul,map_one,map_ofNat]
    ring
  rw [hx₁,WP.x,div_mul_cancel₀ _ (sub_ne_zero.mpr R.E.hd),sub_add_cancel,
    ←WP.similarP s.ne (scales_back s) (v:ℂ),WP.eq_of_period L hm]

theorem preserve (s:R.PlaceAt ⊤) (P:Split A 2) : g B.μ=B.μ := by
  obtain ⟨T⟩:=R.factor (show 0<2 by decide)
  have ha:=drop_mark s T P B.D.ha B.D.ta (t:=0)
    (by rw [map_zero,WP.x,sub_self,zero_div])
  have hb:=drop_mark s T P B.D.hb B.D.tb (t:=1)
    (by rw [map_one,WP.x,div_self (sub_ne_zero.mpr B.D.hd)])
  rw [map_zero,map_zero,zero_mul,zero_add] at ha
  rw [map_one,map_one,one_mul,sub_add_cancel] at hb
  apply ιc.injective
  change (ιc.comp g.toRingHom) B.μ=_
  rw [R.e,B.eq,←add_right_inj (1:ℂ),R.E.trace,B.D.trace,ha,hb,←mul_sub,
    mul_left_comm (-3:ℂ),mul_div_mul_left _ _ (pow_ne_zero 2 s.ne)]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Unoriented ideal j-values move by a single ideal class.
Raising to the class number is enough to fix the *marked* parameter.
No reciprocity theorem requiring Frobenius density is imported. -/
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


theorem ideal_full (I:Ideal A) : Full 1 I I.toAddSubgroup :=
  ⟨le_rfl,fun x hx=>by rw [Nat.cast_one,one_mul];exact hx⟩

theorem full_eq (hf:Full 1 I H) : H=I.toAddSubgroup := by
  refine le_antisymm hf.1 ?_
  intro x hx
  simpa only [Nat.cast_one,one_mul] using hf.2 x hx

variable [Fact p.Prime] [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

theorem class_move (s:R.PlaceAt J) (hi:I≠0) :
    ιc (coordJ ιc o I.toAddSubgroup)=invJ o I.toAddSubgroup ∧
    ιc (g (coordJ ιc o I.toAddSubgroup))=invJ o (J*I).toAddSubgroup := by
  obtain ⟨T⟩:=R.factor (Nat.mul_pos (show 0<1 by decide) (norm_pos hi))
  obtain ⟨c,hc,hg⟩:=s.generator T
  have hm:=moved T s hc hg (Ideal.absNorm_mem I) (ideal_full I)
  rwa [full_eq (image_full hg.mem (ideal_full I))] at hm

theorem class_read [CharZero A] (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) :
    ∃J:(Ideal A)⁰,∀I:Ideal A,I≠0 →
       w.val (coordJ ιc o I.toAddSubgroup)=coordJ ιc o (J.val*I).toAddSubgroup := by
  obtain ⟨R⟩:=motion h B hp hχ w
  obtain ⟨s⟩:=R.itself
  refine ⟨⟨R.integral,mem_nonZeroDivisors_of_ne_zero R.integral_ne⟩,?_⟩
  intro I hi
  apply ιc.injective
  exact (class_move s hi).2.trans (class_move s (mul_ne_zero R.integral_ne hi)).1.symm

theorem base_fix [CharZero A] (R:Motion h B (ιc.comp g.toRingHom))
    (hfix:g (coordJ ιc o (1:Ideal A).toAddSubgroup)=coordJ ιc o (1:Ideal A).toAddSubgroup) : Nonempty (R.PlaceAt ⊤) := by
  obtain ⟨s⟩:=R.itself
  obtain ⟨ho,hm⟩:=class_move s (show (1:Ideal A)≠0 from one_ne_zero)
  rw [mul_one] at hm
  change ιc (g (coordJ ιc o (1:Ideal A).toAddSubgroup))=invJ o R.integral.toAddSubgroup at hm
  rw [hfix] at hm
  obtain ⟨u,v,hu,hv,hc⟩:=invJ_scale o
    (Nat.mul_pos (by decide : 0<1) (norm_pos R.integral_ne))
    (Nat.mul_pos (by decide : 0<1) (norm_pos (one_ne_zero:(1:Ideal A)≠0)))
    (full_wide (Ideal.absNorm_mem _) (ideal_full R.integral))
    (full_wide (Ideal.absNorm_mem _) (ideal_full 1)) (hm.symm.trans ho)
  rw [scale_ideal,scale_ideal,Ideal.one_eq_top] at hc
  exact s.pass hu hv (Ideal.ext (fun x=>(congrArg (fun H:AddSubgroup A=>x∈H) hc).to_iff))

variable [Fintype (ClassGroup A)]

theorem fixed_class [CharZero A] (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) :
    (w^Fintype.card (ClassGroup A)).val (coordJ ιc o (1:Ideal A).toAddSubgroup)=coordJ ιc o (1:Ideal A).toAddSubgroup := by
  obtain ⟨J,hJ⟩:=class_read h B hp hχ w
  have hi (n:ℕ) : (w^n).val (coordJ ιc o (1:Ideal A).toAddSubgroup)=coordJ ιc o (J.val^n).toAddSubgroup := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change w.val ((w^n).val _)=_
      rw [ih,hJ _ (pow_ne_zero _ (nonZeroDivisors.ne_zero J.property))]
  let d:=Fintype.card (ClassGroup A)
  have he : ClassGroup.mk0 (J^d)=ClassGroup.mk0 1:=by
    rw [map_pow,map_one]
    simpa only [Nat.card_eq_fintype_card] using (pow_card_eq_one' (x:=ClassGroup.mk0 J))
  obtain ⟨u,v,hu,hv,hc⟩:=ClassGroup.mk0_eq_mk0_iff.mp he
  have hs : scale u (J.val^d).toAddSubgroup=scale v (1:Ideal A).toAddSubgroup:=by
    rw [scale_ideal,scale_ideal]
    exact congrArg (fun I:Ideal A=>I.toAddSubgroup) hc
  exact (hi d).trans (congrArg (Function.invFun ιc) (invJ_eq o hu hv hs))

theorem fixed_parameter [CharZero A] (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) (hd:2∣N) (e:A→+*ℤ_[2]) :
    (w^Fintype.card (ClassGroup A)).val B.μ=B.μ := by
  obtain ⟨R⟩:=motion h B hp hχ (w^Fintype.card (ClassGroup A))
  obtain ⟨s⟩:=base_fix R (fixed_class h B hp hχ w)
  obtain ⟨P,_,_⟩:=dyadic_pair o hd e 1
  rw [pow_one] at P
  exact preserve s P

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
