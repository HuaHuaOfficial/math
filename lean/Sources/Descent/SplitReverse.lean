import ReceiverSplitCenter
import DotsRamOdd

/-! The literal conductor-one marking read by the ordinary extension.
Only its 2-component is reversed; all odd quotients, including higher
prime powers, remain the same. The original embedding into C₂ stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Facing
open Tate Tate.DyadicMarker Head AstraQuadraticOrder Ideal
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

variable {A:Type} [CommRing A] {p N:ℕ} {f:Form p N}
   {o:Oriented A f} {π ρ:A→+*ZMod N}

structure Reverse (o:Oriented A f) (π ρ:A→+*ZMod N) : Prop where
  even : ∀j:ℕ,∀h:2^j∣N, Head.part ρ h=(Head.part π h).comp o.twin
  odd : ∀d:ℕ,Odd d→∀h:d∣N, Head.part ρ h=Head.part π h

theorem component {d ℓ:ℕ} {hd:d∣N} {hℓ:ℓ∣N} (h:d∣ℓ)
    (hu:Head.part ρ hℓ=Head.part π hℓ) :
    Head.part ρ hd=Head.part π hd := by
  have he:ZMod.castHom hd (ZMod d)=(ZMod.castHom h (ZMod d)).comp
      (ZMod.castHom hℓ (ZMod ℓ)) := Subsingleton.elim _ _
  unfold Head.part at *
  rw [he, RingHom.comp_assoc, RingHom.comp_assoc, hu]

theorem make [NeZero N] (o:Oriented A f) (π:A→+*ZMod N) :
    ∃ρ:A→+*ZMod N, Reverse o π ρ := by
  obtain ⟨k,q,hq,hN⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  subst N
  have hc:= (Nat.coprime_two_right.mpr hq).symm.pow_left k
  let e:=ZMod.chineseRemainder hc
  let h₂:2^k∣2^k*q:=dvd_mul_right _ _
  let h₀:q∣2^k*q:=dvd_mul_left _ _
  let ρ:=e.symm.toRingHom.comp
    ((Head.part (π.comp o.twin) h₂).prod (Head.part π h₀))
  have hρ (x:A) : e (ρ x)=(Head.part (π.comp o.twin) h₂ x,Head.part π h₀ x) :=
    e.apply_symm_apply _
  have h₁:Head.part ρ h₂=Head.part (π.comp o.twin) h₂ := by
    have he:ZMod.castHom h₂ (ZMod (2^k))=
      (RingHom.fst (ZMod (2^k)) (ZMod q)).comp e.toRingHom := Subsingleton.elim _ _
    apply RingHom.ext
    intro x
    change (ZMod.castHom h₂ (ZMod (2^k))) (ρ x)=Head.part (π.comp o.twin) h₂ x
    rw [he]
    have hfst:=congrArg Prod.fst (hρ x)
    exact hfst
  have h₃:Head.part ρ h₀=Head.part π h₀ := by
    have he:ZMod.castHom h₀ (ZMod q)=
      (RingHom.snd (ZMod (2^k)) (ZMod q)).comp e.toRingHom := Subsingleton.elim _ _
    apply RingHom.ext
    intro x
    change (ZMod.castHom h₀ (ZMod q)) (ρ x)=Head.part π h₀ x
    rw [he]
    have hsnd:=congrArg Prod.snd (hρ x)
    exact hsnd
  refine ⟨ρ,fun j hj=>?_,fun d ho hd=>?_⟩
  · have h' := (Nat.coprime_two_right.mpr hq).symm.pow_left j
    exact component (hd:=hj) (h'.dvd_of_dvd_mul_right hj) h₁
  · exact component ((Nat.coprime_two_right.mpr ho).pow_right k |>.dvd_of_dvd_mul_left hd) h₃

theorem swap_ker {B:Type} [CommRing B] (o:Oriented A f) (e:A→+*B) :
    Ideal.map o.twin (RingHom.ker e)=RingHom.ker (e.comp o.twin) := by
  ext x
  rw [Ideal.mem_map_iff_of_surjective o.twin (fun y=>⟨o.twin y,o.twin_twin y⟩)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [RingHom.mem_ker,RingHom.comp_apply,o.twin_twin]
    exact hy
  · intro hx
    exact ⟨o.twin x,hx,o.twin_twin x⟩

theorem swap_prime (o:Oriented A f) (ω:A) (k:ℕ) :
    Ideal.map o.twin (dyadic ω^k)=dyadic (o.twin ω)^k := by
  rw [Ideal.map_pow,dyadic,dyadic,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton,map_ofNat]

variable [IsDedekindDomain A] [Fintype (ClassGroup A)]

def Reverse.marker (hr:Reverse o π ρ) (S:DyadicAt p π) : DyadicAt p ρ where
  r:=o.twin S.r
  ω:=o.twin S.ω
  root:=by rw [←map_pow,S.root,map_neg,map_natCast]
  half:=by simpa only [map_mul,map_add,map_one,map_ofNat] using congrArg o.twin S.half
  e:=S.e.comp o.twin
  faithful:=S.faithful.comp (Function.LeftInverse.injective o.twin_twin)
  even:=by simpa only [RingHom.comp_apply,o.twin_twin] using S.even
  level:=by
    intro k hk
    change dyadic (o.twin S.ω)^k=RingHom.ker (Head.part ρ hk)
    rw [←swap_prime, S.level k hk,swap_ker,hr.even]
  place:=by
    intro k
    rw [←swap_prime,S.place,swap_ker]
    rfl
  α:=o.twin S.α
  y:=o.twin S.y
  principal:=by rw [←swap_prime,S.principal,Ideal.map_span,Set.image_singleton]
  dual:=by
    rw [←map_one o.twin,←map_sub,←swap_prime,S.dual,Ideal.map_span,Set.image_singleton]
  norm:=by rw [←map_mul,S.norm,map_pow,map_ofNat]
  L:=S.L
  log:=by simpa only [RingHom.comp_apply,o.twin_twin] using S.log
  unit:=S.unit

theorem Reverse.at_two (hr:Reverse o π ρ) (S:DyadicAt p π) {j:ℕ} (h:2^j∣N) :
    RingHom.ker (Head.part ρ h)=RingHom.ker ((red j).comp (S.e.comp o.twin)) :=
  ((hr.marker S).level j h).symm.trans ((hr.marker S).place j)

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem split_zero [NeZero N] {j d:ℕ} (hd:Odd d) (h:2^j*d∣N) (x:A) :
    Head.part ρ h x=0 ↔ Head.part ρ (dvd_trans (dvd_mul_right (2^j) d) h) x=0 ∧
    Head.part ρ (dvd_trans (dvd_mul_left d (2^j)) h) x=0 := by
  obtain ⟨a,ha⟩:∃a:ℕ,(a:ZMod N)=ρ x:=⟨_,ZMod.natCast_zmod_val _⟩
  simp only [Head.part,RingHom.comp_apply,←ha,map_natCast,CharP.cast_eq_zero_iff]
  exact ⟨fun hk=>⟨dvd_trans (dvd_mul_right _ _) hk,dvd_trans (dvd_mul_left _ _) hk⟩,
    fun hk=>((Nat.coprime_two_right.mpr hd).symm.pow_left j).mul_dvd_of_dvd_of_dvd hk.1 hk.2⟩

/-- The same equality holds after adding an arbitrary auxiliary prime and
choosing a vertical ray: it applies to every additive subgroup L. -/
theorem Reverse.at_divisor [NeZero N] (hr:Reverse o π ρ) (S:DyadicAt p π)
    (L:AddSubgroup A) {j d:ℕ} (hd:Odd d) (h:2^j*d∣N) (hd':d∣N) :
    level (Head.part ρ h) L=cut (level (Head.part π hd') L) (Right o S.e) j := by
  apply AddSubgroup.ext
  intro x
  change (x∈L ∧ Head.part ρ h x=0) ↔
    (x∈L ∧ Head.part π hd' x=0) ∧ red j (S.e (o.twin x))=0
  rw [split_zero hd h,hr.odd d hd]
  have he : Head.part ρ (dvd_trans (dvd_mul_right (2^j) d) h) x=0 ↔
      red j (S.e (o.twin x))=0 :=
    SetLike.ext_iff.mp (hr.at_two S _) x
  rw [he]
  tauto

theorem Reverse.full [NeZero N] (hr:Reverse o π ρ) (S:DyadicAt p π)
    (L:AddSubgroup A) {j d:ℕ} (hd:Odd d) (h:2^j*d=N) (hd':d∣N) :
    level ρ L=cut (level (Head.part π hd') L) (Right o S.e) j := by
  have eq:=hr.at_divisor S L hd (dvd_of_eq h) hd'
  subst N
  have he:ZMod.castHom (dvd_refl (2^j*d)) (ZMod (2^j*d))=RingHom.id _:=Subsingleton.elim _ _
  unfold Head.part at eq
  rw [he] at eq
  exact eq

#print axioms make
#print axioms Reverse.marker
#print axioms Reverse.at_two
#print axioms Reverse.at_divisor
#print axioms Reverse.full
end DotsCurve.Center.Receiver.CM.AxisPair.Facing
