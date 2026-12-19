import ReciprocalSums.LocalRamification.RamOdd

/-! Ordinary horizontal return persists on an arbitrary odd additive slice.
The additional period depends on the slice, but the discriminant does not. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.QuadraticOrders Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}

theorem opposite_pow (hd:2∣N) (hm:p%8=7) (t:ℕ) :
    dyadic (1-S.ω)^t = RingHom.ker ((red t).comp (S.e.comp o.twin)) := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd S.e t
  have hh := P.horizontal_mul
  rw [hl,hr,← show dyadic S.ω^t=RingHom.ker ((red t).comp S.e) from S.place t] at hh
  apply mul_left_cancel₀ (pow_ne_zero t (show dyadic S.ω≠0 from
    nonZeroDivisors.ne_zero (Dyadic.prime S.ω).property))
  rw [← mul_pow,dyadic_mul (omega_even hm S.root S.half),span_singleton_pow]
  simpa using hh.symm

theorem right_mem (hd:2∣N) (hm:p%8=7) (t:ℕ) (x:A) :
    x∈cut L (Right o S.e) t ↔ x∈L ∧ x∈dyadic (1-S.ω)^t := by
  rw [opposite_pow S o hd hm]; rfl

theorem odd_return (h:OddSpan L) :
    ∃ d:ℕ,0 < d ∧ ∀ r:ℕ,∀ x:A,S.y^(d*r)*x∈L ↔ x∈L := by
  obtain ⟨m,hm,hL⟩ := h
  let I := span {(m:A)}
  let ρ := Ideal.Quotient.mk I
  have hm₀ : m≠0 := by obtain ⟨k,rfl⟩ := hm;omega
  have hi : I≠⊥ := by
    intro he
    have hu : (m:A)∈I := mem_span_singleton.mpr (dvd_refl _)
    rw [he] at hu
    exact (Nat.cast_ne_zero.mpr hm₀ : (m:A)≠0) hu
  let : Finite (A ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hi
  have hu : IsUnit (ρ S.y) := by
    have he : ρ (m:A)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_span_singleton.mpr (dvd_refl _))
    obtain ⟨k,hk⟩ := hm
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,map_add,map_mul,map_ofNat,
      map_one] at he
    have ha : (2:A ⧸ I)*(-ρ (k:A)) = 1 := by linear_combination -he
    apply IsUnit.of_mul_eq_one (ρ S.α*(-ρ (k:A))^Fintype.card (ClassGroup A))
    rw [←mul_assoc,←map_mul,mul_comm S.y S.α,S.norm,map_pow,map_ofNat,←mul_pow,ha,one_pow]
  obtain ⟨u,hu⟩ := hu
  let d := Nat.card ((A ⧸ I)ˣ)
  refine ⟨d,Nat.card_pos,?_⟩
  have hv : ρ S.y ^ d=1 := by
    rw [←hu,←Units.val_pow_eq_pow_val,show u^d=1 from pow_card_eq_one',Units.val_one]
  intro r x
  have hf : S.y^(d*r)*x-x∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ (S.y^(d*r)*x-x)=0
    rw [map_sub,map_mul,map_pow,pow_mul,hv,one_pow,one_mul,sub_self]
  have hk : S.y^(d*r)*x-x∈L := by
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hf
    rw [ha];exact hL a
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using L.sub_mem hx hk
  intro hx
  simpa only [sub_add_cancel] using L.add_mem hk hx

theorem period (hd:2∣N) (hm:p%8=7) (h:OddSpan L) :
    ∃ d:ℕ,0 < d ∧ ∀ r t:ℕ,
      Dcut o L (Right o S.e) (Fintype.card (ClassGroup A)*d*r+t) *
        (o.i (S.y^(d*r)))^12 = Dcut o L (Right o S.e) t := by
  obtain ⟨d,hp,hL⟩ := odd_return S h
  refine ⟨d,hp,fun r t=>?_⟩
  have he : dyadic (1-S.ω)^(Fintype.card (ClassGroup A)*d*r+t) =
      span {S.y^(d*r)} * dyadic (1-S.ω)^t := by
    rw [pow_add,mul_assoc,pow_mul,S.dual,span_singleton_pow]
  have hz : ((cut L (Right o S.e) (Fintype.card (ClassGroup A)*d*r+t)).map
      o.i.toAddMonoidHom)=scale (o.i (S.y^(d*r))) ((cut L (Right o S.e) t).map
      o.i.toAddMonoidHom) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x∈cut L (Right o S.e) (Fintype.card (ClassGroup A)*d*r+t) at hx
      rw [right_mem S o hd hm,he] at hx
      obtain ⟨a,ha,rfl⟩ := mem_span_singleton_mul.mp hx.2
      exact ⟨_,⟨a,(right_mem S o (L:=L) hd hm t a).mpr ⟨(hL r a).mp hx.1,ha⟩,rfl⟩,(map_mul o.i _ _).symm⟩
    rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    change x∈cut L (Right o S.e) t at hx
    rw [right_mem S o hd hm] at hx
    refine ⟨S.y^(d*r)*x,?_,map_mul o.i _ _⟩
    apply (right_mem S o (L:=L) hd hm _ _).mpr
    rw [he]
    exact ⟨(hL r _).mpr hx.1,mem_span_singleton_mul.mpr ⟨x,hx.2,rfl⟩⟩
  have ny : S.y ≠ 0 := right_ne_zero_of_mul
    (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have nz : o.i (S.y^(d*r)) ≠ 0 :=
    fun h => pow_ne_zero _ ny (o.inj (h.trans (map_zero _).symm))
  unfold Dcut
  rw [hz]
  exact Delta_homogeneous _ nz _

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker

end

/-! A full return on any odd slice has unit volume and carries
the same non-scalar discriminant certificate. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.QuadraticOrders Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}

variable {o}
theorem FrameAt.forward {e:A→+*ℤ_[2]} {c:ℤ} {Y:A}
    (h:FrameAt o (L:=L) e c Y) : Regular o L (Right o e) Y c := by
  obtain ⟨hc,hy,hb,he,_⟩ := h
  refine ⟨hb,?_,?_,?_⟩
  · apply odd_unit
    rw [even_iff,map_sub,map_one,sub_eq_zero]
    simpa [Right] using he
  · simpa using (Int.cast_ne_zero.mpr hc.ne' : (c:ℂ)≠0)
  rw [map_intCast];exact (firstZ hc hy).coe_im_pos

private theorem unit_row {x:ℕ→K₂} {d:ℕ} (hd:0 < d)
    (hx:∀i,x (i+1)^2=x i*((x i+48)*x (i+1)+4096))
    (he:∀r,x (d*r)=x 0)
    (hu:∀r,(∏ i∈Finset.range (d*r), ‖x i‖)=1) :
    ∀i, ‖x i‖=1 := by
  have down (i:ℕ) (hi:‖x i‖<1) (j:ℕ) (hj:i≤j) : ‖x j‖<1 := by
    induction j, hj using Nat.le_induction with
    | base => exact hi
    | succ t ht ih => exact below (hx _) ih
  have head : 1≤‖x 0‖ := by
    by_contra! hn
    have hc := hu 1
    rw [mul_one,← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hd)] at hc
    have hl := Finset.prod_le_one₀ (s:=(Finset.range d).erase 0) (f:=fun i=>‖x i‖)
      (fun i _=>norm_nonneg _) (fun i _=>(down 0 hn i (Nat.zero_le _)).le)
    exact hn.not_ge (hc ▸ (mul_le_of_le_one_right (norm_nonneg (x 0)) hl))
  have lower (i:ℕ) : 1≤‖x i‖ := by
    by_contra! hn
    have hh := down i hn (d*i) (Nat.le_mul_of_pos_left i hd)
    rw [he] at hh
    exact head.not_gt hh
  intro i
  have hc := hu (i+1)
  have hi : i∈Finset.range (d*(i+1)) :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_mul_of_pos_left _ hd))
  rw [←Finset.mul_prod_erase _ _ hi] at hc
  exact le_antisymm ((le_mul_of_one_le_right (norm_nonneg _)
    (Finset.one_le_prod₀ (s:=(Finset.range (d*(i+1))).erase i)
      (f:=fun j=>‖x j‖) (fun j _=>lower j))).trans_eq hc) (lower i)

variable [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
private theorem stamp_odd (hm : p%8=7) {d : ℕ} (hd : 0<d) {w : A}
    (hw : dyadic (1-S.ω)^(d*12) = span {w}) (e : A →+* K₂) :
    Tag p d (e w) := by
  have hp := (Fact.out : p.Prime)
  have hr : (-S.r)^2 = -(p:A) := by simpa using S.root
  have ht : 2*(1-S.ω)=1+ -S.r := by linear_combination -S.half
  have hn : Algebra.norm ℤ w = 2^(d*12) := by
    have he := congrArg absNorm hw
    rw [map_pow,(ReciprocalSums.QuadraticOrders.dyadic_norm hp hm S.root S.half).2,
      absNorm_span_singleton] at he
    rw [←Int.natAbs_of_nonneg (ReciprocalSums.QuadraticOrders.norm_nonneg hp S.root w),
        ←he,Nat.cast_pow,Nat.cast_ofNat]
  have hn₂ : (2:ℤ) ∣ Algebra.norm ℤ w := by
    rw [hn]
    exact dvd_pow_self _ (by omega)
  have ha := primitive_trace hp hm hr ht hw hn₂
  obtain ⟨b,_,_,hb⟩ := ReciprocalSums.QuadraticOrders.coordinates hp S.root w
  refine ⟨Algebra.trace ℤ A w,b,?_,hb.trans (by rw [hn]),?_⟩
  · intro h
    apply ha
    apply (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow (n:=2)
    rw [h,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hb
    rw [hb]
    exact dvd_mul_of_dvd_right hn₂ _
  have hc := congrArg e (ReciprocalSums.QuadraticOrders.char_eq w)
  simpa only [map_pow,map_sub,map_mul,map_intCast,map_ofNat,hn,Int.cast_pow,Int.cast_ofNat] using hc

variable (o) {σ:ℂ→+*K₂} (hσ:∀a, σ (o.i a)=incl (S.e a))
include hσ in
theorem odd_marked (hd:2∣N) (hm:p%8=7) (h:OddSpan L) :
    Fingerprint p (σ (Jcut o L (Right o S.e) 0)) := by
  obtain ⟨c,Y,hc⟩ := OddSpan.frame o S.e h hd
  obtain ⟨m,hp,hret⟩ := period S o hd hm h
  let D := Dcut o L (Right o S.e)
  let J := Jcut o L (Right o S.e)
  let d := Fintype.card (ClassGroup A)*m
  have hd' : 0 < d := Nat.mul_pos Fintype.card_pos hp
  have hne (i:ℕ) : D i≠0 := hc.forward.nonzero i
  let x := fun i:ℕ=>σ (J i)
  have step (i:ℕ) : x (i+1)^2=x i*((x i+48)*x (i+1)+4096) :=
    (hc.forward.next i).map σ
  have he (r:ℕ) : x (d*r)=x 0 := by
    apply congrArg σ
    have hy : S.y ≠ 0 := right_ne_zero_of_mul
      (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
    have nz : o.i (S.y^(m*r)) ≠ 0 :=
      fun h => pow_ne_zero _ hy (o.inj (h.trans (map_zero _).symm))
    have hs (t:ℕ) : D (d*r+t)*(o.i (S.y^(m*r)))^12=D t := hret r t
    change D (d*r)/D (d*r+1)=D 0/D 1
    rw [←hs 0,←hs 1,add_zero,mul_div_mul_right _ _ (pow_ne_zero 12 nz)]
  have prod (j:ℕ) : (∏ i∈Finset.range j, J i)=D 0/D j := by
    induction j with
    | zero => rw [Finset.range_zero,Finset.prod_empty,div_self (hne 0)]
    | succ j ih =>
      rw [Finset.prod_range_succ,ih]
      exact div_mul_div_cancel₀ (hne j)
  have ht (r:ℕ) : (∏ i∈Finset.range (d*r), x i)=σ ((o.i (S.y^(m*r)))^12) := by
    unfold x
    rw [←map_prod,prod]
    apply congrArg σ
    rw [div_eq_iff (hne _),mul_comm]
    exact (hret r 0).symm
  have unit (r:ℕ) : (∏ i∈Finset.range (d*r), ‖x i‖)=1 := by
    rw [←norm_prod,ht,map_pow,map_pow,map_pow,hσ,norm_pow,norm_pow]
    suffices h0 : ‖incl (S.e S.y)‖=1 by rw [h0,one_pow,one_pow]
    have h0 := horizontal_turn S o hσ (1:(Ideal A)⁰)
    rw [←norm_prod,←map_prod,turn,map_pow,hσ,norm_pow] at h0
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
      (by decide : 12≠0)).mp (h0.trans (one_pow 12).symm)
  refine ⟨d,x,hd',rfl,unit_row hd' step he unit,step,he,?_⟩
  intro r hr
  rw [ht,← map_pow]
  have hs : dyadic (1-S.ω)^(d*r)=span {S.y^(m*r)} := by
    unfold d
    rw [mul_assoc,pow_mul,S.dual,span_singleton_pow]
  exact stamp_odd S hm (d:=d*r) (Nat.mul_pos hd' hr) (w:=(S.y^(m*r))^12)
    (by rw [pow_mul,hs,span_singleton_pow]) (σ.comp o.i)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
