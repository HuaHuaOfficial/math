import ReciprocalSums.CMForms.CMGrowthAll
import ReciprocalSums.LocalFields.OneLinear
import ReciprocalSums.Ramification.Character
import ReciprocalSums.LocalFields.OneMoved
import ReciprocalSums.Descent.Norms.Source
import ReciprocalSums.LocalFields.OneUnique

/-! Geometric reflection of the FIRST j-invariant. Conjugation
changes the orientation of the N-level, so no identification of the
whole pair with its reflected pair is made. The dyadic parameter itself
is unambiguously recovered from the first j. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage Filter
open scoped Classical ComplexConjugate nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

theorem reflect_period (L M:PeriodPair) (h:∀z:ℂ,z∈L.lattice↔conj z∈M.lattice) :
    conj (cusp L.lattice.toAddSubgroup)=cusp M.lattice.toAddSubgroup := by
  let e : L.lattice ≃ M.lattice :=
    { toFun := fun x => ⟨conj x.val,(h _).mp x.property⟩
      invFun := fun x => ⟨conj x.val,(h _).mpr (by rw [starRingEnd_self_apply];exact x.property)⟩
      left_inv := fun _ => Subtype.ext (starRingEnd_self_apply _)
      right_inv := fun _ => Subtype.ext (starRingEnd_self_apply _) }
  have hg (n:ℕ) : conj (L.G n)=M.G n := by
    rw [PeriodPair.G,PeriodPair.G,Complex.conj_tsum,←e.tsum_eq]
    apply tsum_congr
    intro x
    change conj (((x:ℂ)^n)⁻¹) = ((conj (x:ℂ))^n)⁻¹
    rw [map_inv₀,map_pow]
  have h₂ : conj L.g₂=M.g₂ := by
    rw [PeriodPair.g₂,PeriodPair.g₂,map_mul,hg,map_ofNat]
  have h₃ : conj L.g₃=M.g₃ := by
    rw [PeriodPair.g₃,PeriodPair.g₃,map_mul,hg,map_ofNat]
  rw [cusp,cusp,←WD.of_ne (WD.nonzero_period L),←WD.of_ne (WD.nonzero_period M)]
  change conj (WD.disc L / (1728 * L.g₂ ^ 3)) = WD.disc M / (1728 * M.g₂ ^ 3)
  simp only [WD.disc,map_div₀,map_sub,map_mul,map_pow,h₂,h₃,map_ofNat]

variable {A:Type} [CommRing A] {p N n q:ℕ} {f:Form p N} {o:Oriented A f}
    {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {I:Ideal A} {u:U n}

theorem reflect_embed (o:Oriented A f) (x:A) : o.i (o.twin x) = conj (o.i x) := by
  have he : o.i.comp o.twin = (starRingEnd ℂ).comp o.i := by
    apply o.ext
    simp only [RingHom.comp_apply,Oriented.twin_root,map_sub,map_neg,map_natCast,
      o.at_root,Form.w,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
    ring
  exact DFunLike.congr_fun he x

theorem reflect_ideal (o:Oriented A f) (I:Ideal A) (x:A) :
    o.twin x ∈ I.map o.twin ↔ x∈I := by
  constructor
  · intro h
    have h' := Ideal.mem_map_of_mem o.twin h
    rw [Ideal.map_map,show o.twin.comp o.twin=RingHom.id A from
      RingHom.ext fun z=>o.twin_twin z,Ideal.map_id,o.twin_twin] at h'
    exact h'
  exact Ideal.mem_map_of_mem _

theorem reflect_clean (o:Oriented A f) (h:Clean I N) : Clean (I.map o.twin) N := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  have hs := congrArg (Ideal.map o.twin) h.sup_eq
  simpa only [Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.map_top] using hs

theorem reflect_orbit (D:Fibre e o n) (I:Ideal A) (u:U n) (z:ℂ) :
    z ∈ (D.orbit I u).map o.i.toAddMonoidHom ↔
    conj z ∈ (D.orbit (I.map o.twin) u⁻¹).map o.i.toAddMonoidHom := by
  have hr (x:A) : o.twin x ∈ D.orbit (I.map o.twin) u⁻¹ ↔ x∈D.orbit I u := by
    simp only [Fibre.orbit,D.mem_left,reflect_ideal,D.left_eq,D.right_eq]
    simp only [RingHom.comp_apply,o.twin_twin]
    apply and_congr_right
    intro _
    constructor
    · intro he
      rw [he,←mul_assoc,Units.mul_inv,one_mul]
    · intro he
      rw [he,←mul_assoc,Units.inv_mul,one_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨o.twin x,(hr _).mpr hx,reflect_embed o x⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨o.twin x,(hr _).mp (by rw [o.twin_twin];exact hx),?_⟩
    change o.i x=conj z at he
    change o.i (o.twin x)=z
    rw [reflect_embed,he,starRingEnd_self_apply]

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] {t:ℤ_[2]}

theorem reflect_parameter (h:Parameter e o I t) :
    Parameter e o (I.map o.twin) (-t) := by
  obtain ⟨a,b,⟨x,hx,u,hu,ht⟩,⟨y,hy,v,hv,hs⟩,rfl⟩ := h
  refine ⟨b,a,⟨o.twin y,?_,v,hv,hs⟩,⟨o.twin x,?_,u,?_,ht⟩,by abel⟩
  · rw [←Ideal.map_pow,hy,Ideal.map_span,Set.image_singleton]
  · rw [←Ideal.map_pow,hx,Ideal.map_span,Set.image_singleton]
  · rw [RingHom.comp_apply,o.twin_twin,hu]

variable [NeZero N] [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {ιc:AA→+*ℂ} {χ:Quad ℚ} {P:Reps A N q} {a:ClassGroup A→ℤ_[2]} {τ:Γ ℚ}

/-- The equality concerns the head, not the orientation of the N-isogeny. -/
theorem reflect_head (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ha:Labels (e:=e) (o:=o) P a)
    (hc:∀x:AA,ιc (τ x)=conj (ιc x)) (D:Fibre e o n) (d:Disk A n) :
    ∃v:Disk A n, coord a v= -coord a d ∧
      τ (liftJ ιc (D.genuine π P d) 0)=liftJ ιc (D.genuine π P v) 0 := by
  let I := (P.rep d.1).val
  let J := I.map o.twin
  have hj : Clean J N := reflect_clean o (P.hN d.1)
  let J₀ : (Ideal A)⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero (by
    obtain ⟨x,hx,h₁⟩ := hj.residue π
    intro he
    rw [he] at hx
    have hx' : x=0 := hx
    rw [hx',map_zero] at h₁
    have hN : N∣1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by rw [Nat.cast_one,h₁])
    exact Nat.prime_two.not_dvd_one (hd.trans hN))⟩
  let c := ClassGroup.mk0 J₀
  obtain ⟨k,hk⟩ := normalize_all D π (I:=J₀) (J:=P.rep c) (hj.smaller hd)
    ((P.hN c).smaller hd) (P.at_class c).symm
  have hw := hk 1 d.2⁻¹
  rw [one_mul,one_mul,D.clean_eq π hj,D.clean_eq π (P.hN c)] at hw
  refine ⟨(c,k*d.2⁻¹),?_,?_⟩
  · have H := D.intrinsic π hu (hj.smaller hd) ((P.hN c).smaller hd)
      (reflect_parameter (ha d.1)) (ha c) hw
    have hc' : Dyadic.digit n (d.2⁻¹) = -Dyadic.digit n d.2 := by
      rw [eq_neg_iff_add_eq_zero,←digit_mul,inv_mul_cancel]
      exact (digit_kernel _ _).mpr (.inl rfl)
    change red n (a c) - Dyadic.digit n (k*d.2⁻¹) = -(red n (a d.1) - Dyadic.digit n d.2)
    rw [←H,map_neg,hc']
    abel
  · apply ιc.injective
    rw [hc,Distinguish.coordinate S ho hd,Distinguish.coordinate S ho hd,map_inv₀,inv_inj]
    have hw' := congrArg ji hw
    change cusp ((D.orbit J d.2⁻¹).map o.i.toAddMonoidHom)=
       cusp ((D.orbit (P.rep c).val (k*d.2⁻¹)).map o.i.toAddMonoidHom) at hw'
    refine Eq.trans ?_ hw'
    obtain ⟨L,hL⟩ := Distinguish.orbit_chart D I d.2
      (Ideal.absNorm_pos_of_nonZeroDivisors (P.rep d.1)) (Ideal.absNorm_mem _)
    obtain ⟨M,hM⟩ := Distinguish.orbit_chart D J d.2⁻¹
      (Ideal.absNorm_pos_of_nonZeroDivisors J₀) (Ideal.absNorm_mem _)
    rw [←hL,←hM]
    apply reflect_period
    intro z
    change z∈L.lattice.toAddSubgroup ↔ conj z∈M.lattice.toAddSubgroup
    rw [hL,hM]
    exact reflect_orbit D I d.2 z

variable {b:cutGroup χ→ℤ_[2]}

theorem anti (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ha:Labels (e:=e) (o:=o) P a)
    (hc:∀x:AA,ιc (τ x)=conj (ιc x))
    (h:∀g:cutGroup χ,Law ιc o e π P a g (b g))
    (g r:cutGroup χ) (hr:r.val=τ*g.val*τ) : b r= -b g := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨D⟩ := fibre_exists o e hd n
  let d:Disk A n := (1,1)
  obtain ⟨v,hv,hv'⟩ := reflect_head S ho hd hu ha hc D d
  obtain ⟨u,hu'⟩ := h g n D
  obtain ⟨w,hw,hw'⟩ := reflect_head S ho hd hu ha hc D (u v)
  obtain ⟨s,hs⟩ := h r n D
  have HH : liftJ ιc (D.genuine π P (s d)) 0=liftJ ιc (D.genuine π P w) 0 := by
    have hx : g.val (liftJ ιc (D.genuine π P v) 0)=liftJ ιc (D.genuine π P (u v)) 0 :=
      congrFun (hu' v).2 0
    calc
      _ = r.val (liftJ ιc (D.genuine π P d) 0) := (congrFun (hs d).2 0).symm
      _ = _ := by rw [hr,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hv',hx,hw']
  have hl := Distinguish.label S ho hd hu ιc D P ha _ _ HH
  rw [(hs _).1,hw,(hu' _).1,hv] at hl
  change red n (b r)=red n (-b g)
  rw [map_neg]
  linear_combination hl


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end

/-! Inertia at every odd prime is killed, not just at
primes outside a finite set.  We adapt ReciprocalSums.RayClassGroups.Order.normal_ker,
absolute_kernel and inertia_power: these take all Frobenii inside H
as an input and only treat one ramified prime.  Here every square is
inside H, so we replace Frobenius by its square and use p²-1. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray.OddPart
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups NumberField IntermediateField
open scoped Classical Pointwise
variable {H : Subgroup GI} [H.Normal] {n r : ℕ} {φ : H →* Digit n}

theorem normal_ker (hu : ∀ u ∉ H,∀ x y:H,y.val=u*x.val*u⁻¹→φ y=(φ x)⁻¹) :
    (φ.ker.map H.subtype).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ u
  refine ⟨adj H u x,?_,rfl⟩
  change φ x=1 at hx
  change φ (adj H u x)=1
  by_cases h : u∈H
  · let a : H := ⟨u,h⟩
    have he : adj H u x=a*x*a⁻¹ := rfl
    rw [he,map_mul,map_inv,map_mul,hx,mul_one,mul_inv_cancel]
  rw [hu u h x (adj H u x) rfl,hx,inv_one]

theorem absolute_kernel (ho : IsOpen (H:Set GI)) (hc : Continuous φ)
    (hu : ∀ u ∉ H,∀ x y:H,y.val=u*x.val*u⁻¹→φ y=(φ x)⁻¹) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L) (_ : Normal ℚ L),
      ((AlgEquiv.restrictNormalHom L).comp H.subtype).ker = φ.ker := by
  let N := φ.ker.map H.subtype
  let : N.Normal := normal_ker hu
  have hh : IsOpen (φ.ker : Set H) :=
    (isOpen_discrete ({1} : Set (Digit n))).preimage hc
  have hn : IsOpen (N : Set GI) := ho.isOpenMap_subtype_val _ hh
  let L := fixedField N
  have he : L.fixingSubgroup=N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen hn⟩
  let : Normal ℚ L := by dsimp only [L];infer_instance
  refine ⟨L,finite_fixed hn,inferInstance,?_⟩
  ext x
  change x.val∈(AlgEquiv.restrictNormalHom L).ker ↔ _
  rw [L.restrictNormalHom_ker,he]
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [←show y=x from Subtype.ext he]
  exact fun hx => ⟨x,hx,rfl⟩

theorem inertia_power (ho : IsOpen (H:Set GI)) (hc : Continuous φ)
    (hu : ∀ u ∉ H,∀ x y:H,y.val=u*x.val*u⁻¹→φ y=(φ x)⁻¹)
    (hp : r.Prime) (h2 : ¬r∣2) (hs : ∀ g : GI, g^2∈H)
    {τ : H} (ht : AtInertia r τ.val) : (φ τ)^(r^2-1)=1 := by
  have : Fact r.Prime := ⟨hp⟩
  obtain ⟨L,hL,hN,hker⟩ := absolute_kernel ho hc hu
  let π : H →* (L ≃ₐ[ℚ] L) := (AlgEquiv.restrictNormalHom L).comp H.subtype
  have he (u v : H) : π u=π v ↔ φ u=φ v := by
    rw [←inv_mul_eq_one,←map_inv,←map_mul,←MonoidHom.mem_ker,show π.ker=φ.ker from hker,
      MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  obtain ⟨Q,hQ,hq,hτ⟩ := ht
  obtain ⟨g,hg⟩ := abs_frob_at (p:=r) Q
  let σ : H := ⟨g^2,hs g⟩
  let k := FractionRing (ZI ⧸ Q)
  let : CharP k r := IsFractionRing.charP (ZI ⧸ Q) r
  let κ := algebraMap (ZI ⧸ Q) k
  let ρ := (κ.comp (Ideal.Quotient.mk Q)).comp (algebraMap (𝓞 L) ZI)
  have hn : (2:k)≠0 := by simpa using mt (CharP.cast_eq_zero_iff k r 2).mp h2
  have hi : ∀ x, ρ (sigmaInt (π τ) x)=ρ x := by
    intro x
    simp only [ρ,π,RingHom.comp_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
      restrict_integer,hτ]
  have hsq (x:ZI) : Ideal.Quotient.mk Q ((g^2) • x) = Ideal.Quotient.mk Q x ^ (r^2) := by
    rw [sq,mul_smul,hg,hg,sq,pow_mul]
  have hr : ∀ x, ρ (sigmaInt (π σ) x)=ρ x^(r^2) := by
    intro x
    simp only [ρ,π,σ,RingHom.comp_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
      restrict_integer,hsq]
    rw [map_pow]
  have hst : π σ*π τ=π τ*π σ := by
    rw [←map_mul,←map_mul,he,map_mul,map_mul,mul_comm]
  have ht' : (π τ)^(2^n:ℕ)=1 := by
    rw [←map_pow,←map_one π,he,map_pow,map_one]
    have hcard : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : φ τ ^ Nat.card (Digit n)=1 := pow_card_eq_one'
    rwa [hcard] at hh
  rw [←map_pow,←map_one φ,←he,map_pow,map_one]
  exact ReciprocalSums.TameRamification.finite_tame (pow_pos hp.pos 2) hn hr hi hst ht'


theorem reversed (ho:IsOpen (H:Set GI)) (hs:∀g:GI,g^2∈H)
    (t:H→*ReciprocalSums.OnePlace.Dyadic) (ht:Continuous t)
    (hu:∀u∉H,∀x y:H,y.val=u*x.val*u⁻¹→t y=(t x)⁻¹) : Reversed t := by
  refine ⟨ht,?_,hu⟩
  rintro x ⟨_,p,hp,h₂,hi⟩
  have hz : t x ^ (p^2-1)=1 := by
    apply Multiplicative.toAdd.injective
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have h : ((shave n).comp t x)^(p^2-1)=1 := inertia_power ho
      ((shave_cont n).comp ht) (by
        intro u hu' a b he
        rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hu u hu' a b he,map_inv])
       hp h₂ hs hi
    rw [MonoidHom.comp_apply,←map_pow,←map_one (shave n)] at h
    exact congrArg Multiplicative.toAdd h
  apply Multiplicative.toAdd.injective
  have hx : (p^2-1:ℕ) • (t x).toAdd=0 := congrArg Multiplicative.toAdd hz
  have he : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  rw [nsmul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray.OddPart
end

/-! Same-sample, actual arithmetic eigensums.
The index loss d on the original integral coordinate is retained.
No mod-torsion or mod-two eigenvector is substituted for the
characteristic-zero tensor, and no rational point is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders NumberField QSeries.Quay
open scoped Classical ComplexConjugate nonZeroDivisors
variable {χ:Quad ℚ} {τ:Γ ℚ} {t:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

theorem reversal (hc:χ τ= -1) (hc₂:τ^2=1) (ht:Continuous t)
    (h:∀ g r:cutGroup χ,r.val=τ*g.val*τ→t r=(t g)⁻¹) :
    ReciprocalSums.OnePlace.Reversed t := by
  refine OddPart.reversed (cut_open χ) ?_ t ht ?_
  · intro g
    change χ (g^2)=1
    rw [map_pow]
    rcases Int.units_eq_one_or (χ g) with h|h <;> rw [h] <;> simp
  · intro u hu x y he
    have hu' : χ u= -1 := (Int.units_eq_one_or _).resolve_left hu
    let v : cutGroup χ := ⟨u*τ⁻¹,by
      change χ (u*τ⁻¹)=1
      rw [map_mul,map_inv,hu',hc,mul_inv_cancel]⟩
    let r := ReciprocalSums.RayClassGroups.adj (cutGroup χ) τ x
    have hr : t r=(t x)⁻¹ := h x r (by
      change τ*x.val*τ⁻¹=τ*x.val*τ
      rw [inv_eq_of_mul_eq_one_right ((sq τ).symm.trans hc₂)])
    have hh : y = v*r*v⁻¹ := by
      apply Subtype.ext
      change y.val=u*τ⁻¹*(τ*x.val*τ⁻¹)*(u*τ⁻¹)⁻¹
      rw [he];group
    rw [hh,map_mul,map_inv,map_mul,hr,mul_comm (t v),mul_assoc,mul_inv_cancel,mul_one]

variable {p q N:ℕ} {m:ℚ} {M:Model}
    {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]

def Realized (χ:Quad ℚ) (m:ℚ) (M:Model) (X:WithEis W p N q) (ιc:AA→+*ℂ) : Prop :=
  ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
  ∃ d:ℕ, ∃ t:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic,
    ReciprocalSums.OnePlace.Reversed t ∧ Function.Surjective t ∧
    let b := fun g => (2:ℤ_[2])^d * (t g).toAdd
    (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧ Detected m M X ιc a b

theorem realized [Algebra.IsQuadraticExtension ℤ (𝓞 W)] [NeZero N]
    (X:WithEis W p N q) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) (h:Survives m M X)
    (ιc:AA→+*ℂ) (hc:∀x:AA,ιc (τ x)=conj (ιc x)) (ht:RealConj τ) :
    Realized χ m M X ιc := by
  obtain ⟨a,ha,b,hb,hadd,hl,hD⟩ := detected X ho hχ hu h ιc
  have hf : Fans X.πN := by
    obtain ⟨v,hv⟩ := X.marked hu
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hv r hr
    exact ⟨h,P,hP⟩
  have hn := shift_ne X.S ho X.even hf hχ hl
  obtain ⟨d,t,ht',hs,he⟩ := primitive hb hadd hn
  have hr : ReciprocalSums.OnePlace.Reversed t := by
    refine reversal (ht.outside (Fact.out:p.Prime).pos hχ) ht.order ht' ?_
    intro g r hr
    apply Multiplicative.toAdd.injective
    change (t r).toAdd= -(t g).toAdd
    apply mul_left_cancel₀ (pow_ne_zero d (by norm_num : (2:ℤ_[2])≠0))
    rw [mul_neg,←he,←he]
    exact anti X.S ho X.even hu ha hc hl g r hr
  have he' : b = fun g => (2:ℤ_[2])^d * (t g).toAdd := funext he
  exact ⟨a,ha,d,t,hr,hs,he' ▸ hl,he' ▸ hD⟩

theorem realized_all [NeZero N] (h:Across m N M) :
    ∃ ιc:AA→+*ℂ,∀ (T q:ℕ) [Fact q.Prime], q≠2→q.Coprime N →
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ)
         (c:CompanionData (T+q+4*N) m p χ),
         letI := cut_number_field c.2.2.2.2.1
         ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ Realized χ m M X ιc := by
  obtain ⟨τ,ht⟩ := real_exists
  obtain ⟨ιc,hc⟩ := ht
  refine ⟨ιc.toRingHom,?_⟩
  intro T q hq hq' hn
  obtain ⟨p,hp,χ,c,X,hX⟩ := h T q hq' hn
  let := cut_number_field c.2.2.2.2.1
  let := quadratic_order (cut_degree c.2.2.2.2.1)
  have ho : p%8=7 := by have := c.2.1; omega
  have hu := (cut_arithmetic hp.out (by have := c.2.1; omega) c.2.2.2.2.1).2
  exact ⟨p,hp,χ,c,X,hX,realized X ho c.2.2.2.2.1 hu hX ιc.toRingHom hc ⟨ιc,hc⟩⟩

open ReciprocalSums.OnePlace in
theorem synchronized {X:WithEis W p N q} {ιc:AA→+*ℂ} (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (h:Realized χ m M X ιc)
    (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (hr:Reversed ψ) (hs:Function.Surjective ψ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      let b := fun g => (2:ℤ_[2])^d*(u.val*(ψ g).toAdd)
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧ Detected m M X ιc a b := by
  obtain ⟨a,ha,d,t,ht,hs',he⟩ := h
  obtain ⟨u,rfl⟩ := (cut_universal hχ (Fact.out:p.Prime) ho).unit hr hs ht hs'
  exact ⟨a,ha,d,u,he⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
