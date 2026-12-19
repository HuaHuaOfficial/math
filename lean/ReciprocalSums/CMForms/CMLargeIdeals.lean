import ReciprocalSums.CMForms.CMOneAction

/-! Split versus scalar action for every sufficiently
large prime ideal. No assumption on principal representatives. -/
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

variable {r:ℕ}

theorem inert_lattice (hf:Full k I H) (hr:r.Coprime k) :
    reduce (Ideal.span {(r:A)}) I H=scale (r:A) H := by
  have ht:IsCoprime (r:ℤ) (k:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa using hr
  obtain ⟨a,b,he⟩:=ht
  have he' := congrArg (fun z:ℤ=>(z:A)) he
  push_cast at he'
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨y,hy,hy'⟩:=Ideal.mem_span_singleton_mul.mp hx'
    refine ⟨y,?_,hy'⟩
    have h₁ : (a:A)*x∈H:=by simpa only [zsmul_eq_mul] using H.zsmul_mem hx a
    have h₂ : (b:A)*((k:A)*y)∈H:=by simpa only [zsmul_eq_mul] using H.zsmul_mem (hf.2 y hy) b
    have eh : (a:A)*x+(b:A)*((k:A)*y)=y := by
      rw [←hy']
      linear_combination y*he'
    exact eh ▸ H.add_mem h₁ h₂
  · rintro ⟨y,hy,rfl⟩
    exact ⟨show (r:A)*y∈H by rw [←nsmul_eq_mul];exact H.nsmul_mem hy r,
      Ideal.mem_span_singleton_mul.mpr ⟨y,hf.1 hy,rfl⟩⟩

theorem inert_hits [CharZero A] (hr:r.Coprime k) (hr₀:0<r) :
    Hits ιc o k (1:cutGroup χ) (Ideal.span {(r:A)}) := by
  intro I hi M hf
  rw [inert_lattice hf hr]
  have he:scale (r:A) M=scale (1:A) (scale (r:A) M):=by
    ext x
    simp [scale]
  change coordJ ιc o M=coordJ ιc o (scale (r:A) M)
  unfold coordJ
  rw [invJ_eq o (Nat.cast_ne_zero.mpr hr₀.ne') one_ne_zero he]

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

omit [Ring.HasFiniteQuotients A] [IsDedekindDomain A] in
theorem kind (o:Oriented A f) (P:Ideal A) [P.IsPrime]
    [Fact r.Prime] [CharP (A ⧸ P) r] :
    P=Ideal.span {(r:A)} ∨ ∃φ:A→+*ZMod r,P=RingHom.ker φ := by
  let F:=A ⧸ P
  let π:=Ideal.Quotient.mk P
  let ι:ZMod r→+*F:=ZMod.castHom (dvd_refl r) _
  have hr:(r:A)∈P:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact CharP.cast_eq_zero _ r
  have hP:Ideal.span {(r:A)}≤P:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)
  by_cases hl:P≤Ideal.span {(r:A)}
  · exact Or.inl (le_antisymm hl hP)
  right
  have hx : ∃x∈P,x∉Ideal.span {(r:A)} := by
    by_contra! he
    exact hl (fun x h=>he x h)
  obtain ⟨x,hx,hx'⟩:=hx
  obtain ⟨a,b,rfl⟩:=o.coords x
  have he:ι (a:ZMod r)+ι (b:ZMod r)*π o.root=0:=by
    rw [map_intCast,map_intCast,←map_intCast π,←map_intCast π,←map_mul,←map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hb:(b:ZMod r)≠0:=by
    intro hb
    rw [hb,map_zero,zero_mul,add_zero] at he
    have ha:=ι.injective (he.trans (map_zero _).symm)
    obtain ⟨s,hs⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd a r).mp ha
    obtain ⟨t,ht⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd b r).mp hb
    apply hx'
    exact Ideal.mem_span_singleton.mpr ⟨(s:A)+(t:A)*o.root,by
      rw [hs,ht,Int.cast_mul,Int.cast_mul,Int.cast_natCast];ring⟩
  let y:ZMod r:=-(a:ZMod r)/(b:ZMod r)
  have hy:ι y=π o.root:=by
    have hb₀ : ι (b:ZMod r)≠0:=fun e=>hb (ι.injective (e.trans (map_zero _).symm))
    apply mul_left_cancel₀ hb₀
    rw [←map_mul,show (b:ZMod r)*y=-(a:ZMod r) from mul_div_cancel₀ _ hb,map_neg]
    exact (eq_neg_of_add_eq_zero_right he).symm
  have onto:Function.Surjective ι:=by
    intro x
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain ⟨c,d,rfl⟩:=o.coords x
    refine ⟨(c:ZMod r)+(d:ZMod r)*y,?_⟩
    rw [map_add,map_mul,hy,map_intCast,map_intCast]
    simp [π]
  let e:=RingEquiv.ofBijective ι ⟨ι.injective,onto⟩
  refine ⟨e.symm.toRingHom.comp π,?_⟩
  ext x
  change x∈P ↔ e.symm (π x)=0
  rw [map_eq_zero_iff _ e.symm.injective]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem base_prime (hp:Prime P) :
    ∃r:ℕ, r.Prime ∧ CharP (A ⧸ P) r := by
  let := Ideal.isPrime_of_prime hp
  let := Ring.HasFiniteQuotients.finiteQuotient hp.ne_zero
  exact ⟨ringChar (A ⧸ P),CharP.prime_ringChar (A ⧸ P),inferInstance⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Factor arbitrary ideals away from one rational bound.
The same product of automorphisms acts simultaneously on every lattice. -/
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


def Ready (ιc:AA→+*ℂ) (o:Oriented A f) (χ:Quad ℚ) (k D:ℕ) : Prop :=
  ∀P:Ideal A,Prime P → ∀r:ℕ,r.Prime → CharP (A ⧸ P) r → D<r →
    ∃g:cutGroup χ,Hits ιc o k g P

def Avoid (a:A) (D:ℕ) : Prop :=
  ∀r:ℕ,r.Prime → r≤D → IsCoprime a (r:A)

theorem ready_of_split [IsDedekindDomain A] [CharZero A] {D:ℕ} (hk:0<k) (ht:k≤D)
    (hh:∀r:ℕ,∀[Fact r.Prime],D<r→∀φ:A→+*ZMod r,
      ∃w:cutGroup χ, Hits ιc o k w (RingHom.ker φ)) :
    Ready ιc o χ k D := by
  intro P hP r hr hc hs
  let := Ideal.isPrime_of_prime hP
  let : Fact r.Prime := ⟨hr⟩
  rcases kind o P (r:=r) with e|⟨φ,e⟩
  · rw [e]
    exact ⟨1,inert_hits (hr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hk (by omega))) hr.pos⟩
  rw [e]
  exact hh _ hs φ

theorem no_small {D r:ℕ} {a:A} [P.IsPrime] (ha:Avoid a D) (hm:a∈P)
    (hr:r.Prime) [CharP (A ⧸ P) r] : D<r := by
  by_contra! hh
  obtain ⟨x,y,e⟩:=ha _ hr hh
  have h:(r:A)∈P:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact CharP.cast_eq_zero _ r
  have h₁ : (1:A)∈P:= e ▸ P.add_mem (P.mul_mem_left x hm) (P.mul_mem_left y h)
  exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h₁)

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

theorem product {D:ℕ} (hh:Ready ιc o χ k D) (I:Ideal A) :
    I≠0 → ∀a∈I,Avoid a D → ∃g:cutGroup χ, Hits ιc o k g I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h;exact (h rfl).elim
  | h₂ I h =>
    rw [show I=1 by rw [Ideal.one_eq_top];exact Ideal.isUnit_iff.mp h]
    exact fun _ _ _ _=>⟨1,hits_one⟩
  | h₃ I P hi hp ih =>
    intro _ a ha he
    let := Ideal.isPrime_of_prime hp
    obtain ⟨r,hr,hc⟩:=base_prime hp
    obtain ⟨v,hv⟩:=hh P hp _ hr hc (no_small (P:=P) he (Ideal.mul_le_left ha) hr)
    obtain ⟨w,hw⟩:=ih hi a (Ideal.mul_le_right ha) he
    exact ⟨v*w,hits_mul hv hw hi⟩

theorem principal {D:ℕ} (hh:Ready ιc o χ k D) {a:A} (ha:a≠0)
    (he:Avoid a D) : ∃g:cutGroup χ,Hits ιc o k g (Ideal.span {a}) :=
  product hh _ (fun e=>ha (Ideal.span_singleton_eq_bot.mp e)) _
    (Ideal.subset_span (Set.mem_singleton a)) he

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
