import ReceiverMarkedLevel
import ReceiverCMTables

/-! RR15a. The old level and the downward 2-chain, including the direction.
The factor Q need not be odd. Odd Q means that the displayed initial segment
is the *whole* 2-primary part. k≥h is exact, not an asymptotic convention. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Head
open Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N Q d h k m : ℕ} {f : Form p N}
    (o : Oriented A f) {π : A →+* ZMod N} {I : Ideal A} {u : ℤ_[2]}

abbrev Image (T : AddSubgroup A) := T.map o.i.toAddMonoidHom

abbrev part {n : ℕ} (π : A →+* ZMod n) {b : ℕ} (hb : b ∣ n) :=
  (ZMod.castHom hb (ZMod b)).comp π

theorem div_left (hn : N=d*Q) : d∣N := ⟨Q,hn⟩
theorem div_right (hn : N=d*Q) : Q∣N := ⟨d,hn.trans (Nat.mul_comm _ _)⟩

theorem divide [NeZero N] (π : A →+* ZMod N) (hn : N=d*Q) (hd : d∣N) (x : A) :
    π ((Q:A)*x)=0 ↔ part π hd x=0 := by
  have hQ : 0<Q := Nat.pos_of_ne_zero fun he => NeZero.ne N (by rw [hn,he,mul_zero])
  obtain ⟨a,ha⟩ : ∃ a : ℕ, (a:ZMod N)=π x := ⟨_,ZMod.natCast_zmod_val _⟩
  change π ((Q:A)*x)=0 ↔ ZMod.castHom hd (ZMod d) (π x)=0
  rw [map_mul,map_natCast,← ha,map_natCast,← Nat.cast_mul,
    CharP.cast_eq_zero_iff (ZMod N) N,CharP.cast_eq_zero_iff (ZMod d) d,
    hn,Nat.mul_comm d,Nat.mul_dvd_mul_iff_left hQ]

variable {b : ℕ}

theorem nlevel (π : A →+* ZMod b) (G : AddSubgroup A) {z : ℂ} (hz : z∈Image o G) :
    b • z ∈ Image o (level π G) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨b • x,⟨G.nsmul_mem hx b,show π (b • x)=0 by simp [nsmul_eq_mul]⟩,
    map_nsmul o.i.toAddMonoidHom _ _⟩

/-- The opposite arrow to isogeny.  No choice of new oriented marks. -/
def dual (π : A →+* ZMod b) (G : AddSubgroup A) :
    (ℂ ⧸ Image o G) →+ (ℂ ⧸ Image o (level π G)) :=
  QuotientAddGroup.map _ _ (b • AddMonoidHom.id ℂ) (fun _ => nlevel o π G)

/-- Diagram I. The old isogeny and this arrow have the required two composites. -/
theorem two_sides (π : A →+* ZMod N) (G : AddSubgroup A) :
    (dual o π G).comp (isogeny π o G) = N • AddMonoidHom.id _ ∧
    (isogeny π o G).comp (dual o π G) = N • AddMonoidHom.id _ := by
  constructor <;> apply AddMonoidHom.ext <;> intro x <;>
    exact QuotientAddGroup.induction_on x (fun _ => rfl)

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [NeZero N]
    (S : DyadicAt p π)

/-- Along S, membership of Qx in the full kernel reads exactly the h-th digit. -/
theorem digit (hn : N=2^h*Q) (x : A) :
    π ((Q:A)*x)=0 ↔ red h (S.e x)=0 := by
  rw [divide π hn (div_left hn)]
  change x∈RingHom.ker (part π (div_left hn)) ↔ x∈RingHom.ker ((red h).comp S.e)
  rw [part,← S.level h (div_left hn),red,← S.place h]

omit [NeZero N] in
theorem strip (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (m h : ℕ) (x : A) :
    x∈H o S.e I (m+h) u ∧ red h (S.e x)=0 ↔
    ∃ y∈H o S.e I m u, (2:A)^h*y=x := by
  change x∈level ((red h).comp S.e) (H o S.e I (m+h) u) ↔ _
  rw [level_power o S.e hd hi hu]
  rfl

theorem factor (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (m : ℕ) :
    level π (H o S.e I (m+h) u) =
    scale ((2:A)^h) (level (part π (div_right hn)) (H o S.e I m u)) := by
  have hv : N=Q*2^h := hn.trans (mul_comm _ _)
  have hv' (y : A) : π ((2:A)^h*y)=0 ↔ part π (div_right hn) y=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using divide π hv (div_right hn) y
  ext x
  change (x∈H o S.e I (m+h) u ∧ π x=0) ↔
    ∃ y, (y∈H o S.e I m u ∧ part π (div_right hn) y=0) ∧ (2:A)^h*y=x
  constructor
  · rintro ⟨hx,hx'⟩
    have hc : red h (S.e x)=0 := (digit S hn x).mp (by rw [map_mul,hx',mul_zero])
    obtain ⟨y,hy,he⟩ := (strip o S hd hi hu m h x).mp ⟨hx,hc⟩
    exact ⟨y,⟨hy,(hv' y).mp (he.symm ▸ hx')⟩,he⟩
  rintro ⟨y,⟨hy,hy'⟩,rfl⟩
  exact ⟨((strip o S hd hi hu m h _).mpr ⟨y,hy,rfl⟩).1,(hv' y).mpr hy'⟩

/-- The scalar 2^h identifies the smaller source lattice with the original source. -/
theorem factor_image (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2)
    (hu : IsUnit u) (m : ℕ) :
    scale ((2:ℂ)^h) (Image o (level (part π (div_right hn)) (H o S.e I m u))) =
    Image o (level π (H o S.e I (m+h) u)) := by
  rw [factor o S hn hd hi hu m,← show o.i ((2:A)^h)=(2:ℂ)^h by rw [map_pow,map_ofNat]]
  exact scale_image o _ _

/-- Holomorphic identification after multiplying the old source by a nonzero scalar. -/
def byScale {U V : AddSubgroup ℂ} {a : ℂ} (ha : a ≠ 0) (he : scale a U = V) :
    (ℂ ⧸ U) ≃+ (ℂ ⧸ V) := by
  let m : (ℂ ⧸ U) →+ (ℂ ⧸ V) :=
    QuotientAddGroup.map U V (AddMonoidHom.mulLeft a) (by
      intro z hz
      change a*z ∈ V
      rw [← he]
      exact ⟨z,hz,rfl⟩)
  refine AddEquiv.ofBijective m ⟨?_,?_⟩
  · rw [← m.ker_eq_bot_iff,eq_bot_iff]
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ z =>
      change ((a*z:ℂ) : ℂ ⧸ V)=0 → (z : ℂ ⧸ U)=0
      rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff,← he]
      rintro ⟨b,hb,hb'⟩
      exact (mul_left_cancel₀ ha (show a*b=a*z from hb')) ▸ hb
  · intro x
    exact QuotientAddGroup.induction_on x fun z => ⟨QuotientAddGroup.mk (z/a),
      congrArg (QuotientAddGroup.mk' V) (mul_div_cancel₀ z ha)⟩

/-- Diagram II. The return factors as first the lowering chain, then the
dual for Q and finally a homothety of the target. -/
theorem diagram (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2)
    (hu : IsUnit u) (m : ℕ) (z : ℂ ⧸ Lat o S.e I u (m+h)) :
    dual o π (H o S.e I (m+h) u) z =
    byScale (pow_ne_zero h (by norm_num)) (factor_image o S hn hd hi hu m)
      (dual o (part π (div_right hn)) (H o S.e I m u)
        (lower o S.e I u m h z)) := by
  induction z using QuotientAddGroup.induction_on with
  | _ w =>
    apply congrArg (QuotientAddGroup.mk' _)
    change N • w=(2:ℂ)^h*(Q • w)
    rw [hn,mul_smul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem scaled_period (hn : N=2^h*Q) {z : ℂ} {x : A} (hx : x∈H o S.e I k u)
    (he : o.i x=(2:ℂ)^h*z) :
    (N:ℂ)*z∈Image o (level π (H o S.e I k u)) ↔ red h (S.e x)=0 := by
  have hg : o.i ((Q:A)*x)=(N:ℂ)*z := by
    rw [map_mul,map_natCast,he,hn,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat];ring
  rw [← digit S hn,← hg]
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact (congrArg π (o.inj hy')).symm.trans hy.2
  intro hp
  have hg' := (H o S.e I k u).nsmul_mem hx Q
  rw [nsmul_eq_mul] at hg'
  exact ⟨_,⟨hg',hp⟩,rfl⟩

theorem period_iff (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (m : ℕ) (z : ℂ) :
    ((N:ℂ)*z∈Image o (level π (H o S.e I (m+h) u)) ∧
      (2:ℂ)^h*z∈Lat o S.e I u (m+h)) ↔ z∈Lat o S.e I u m := by
  constructor
  · rintro ⟨ha,x,hx,he⟩
    obtain ⟨y,hy,hy'⟩ := (strip o S hd hi hu m h x).mp
      ⟨hx,(scaled_period o S hn hx he).mp ha⟩
    refine ⟨y,hy,mul_left_cancel₀ (pow_ne_zero h (by norm_num : (2:ℂ)≠0)) ?_⟩
    change (2:ℂ)^h*o.i y=(2:ℂ)^h*z
    change o.i x=(2:ℂ)^h*z at he
    rw [← he,← hy',map_mul,map_pow,map_ofNat]
  rintro ⟨y,hy,rfl⟩
  obtain ⟨hx,hx'⟩ := (strip o S hd hi hu m h _).mpr ⟨y,hy,rfl⟩
  have he : o.i ((2:A)^h*y)=(2:ℂ)^h*o.i y := by rw [map_mul,map_pow,map_ofNat]
  exact ⟨(scaled_period o S hn hx he).mpr hx',_,hx,he⟩

/-- The exact dyadic segment inside the dual kernel on the very same torus. -/
theorem kernel (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (m : ℕ) :
    (dual o π (H o S.e I (m+h) u)).ker ⊓
    ((2^h:ℕ) • AddMonoidHom.id (ℂ ⧸ Lat o S.e I u (m+h))).ker =
      (lower o S.e I u m h).ker := by
  apply AddSubgroup.ext
  intro t
  induction t using QuotientAddGroup.induction_on with
  | _ z =>
    change (((N • z:ℂ) : ℂ ⧸ Image o (level π (H o S.e I (m+h) u)))=0 ∧
      (((2^h:ℕ) • z:ℂ) : ℂ ⧸ Lat o S.e I u (m+h))=0) ↔
      (z : ℂ ⧸ Lat o S.e I u m)=0
    rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff,
      QuotientAddGroup.eq_zero_iff,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact period_iff o S hn hd hi hu m z

/-- Beyond the available depth, the first failed equality has a genuine torsion
witness. Its two split residues are 0 and 2^k, at level 2^h. -/
theorem outside (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2)
    (u : ℤ_[2]) (hk : k<h) :
    ∃ z : ℂ, (N:ℂ)*z∈Image o (level π (H o S.e I k u)) ∧
      (2:ℂ)^h*z∈Lat o S.e I u k ∧ z∉lattice o I := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd S.e h
  have hI : Clean I (2^h) := by
    unfold Clean;rw [Nat.cast_pow,← Ideal.span_singleton_pow];exact hi.pow_right
  obtain ⟨x,hx,hy⟩ := P.pair_onto hI 0 ((2^k:ℕ):ZMod (2^h))
  rw [hl,RingHom.comp_apply] at hx
  have hyP := hy
  rw [hr,RingHom.comp_apply,RingHom.comp_apply] at hy
  have hm : (x:A)∈H o S.e I k u := by
    refine ⟨x.property,(red_zero k _).mp ?_⟩
    rw [diff,map_sub,map_mul,← red_compat hk.le,← red_compat hk.le (S.e (o.twin x)),
      hx,hy,map_zero,map_natCast,ZMod.natCast_self,mul_zero,sub_zero]
  let z := o.i x/(2:ℂ)^h
  have he : o.i x=(2:ℂ)^h*z := (mul_div_cancel₀ (o.i x) (pow_ne_zero h (by norm_num : (2:ℂ)≠0))).symm
  refine ⟨z,(scaled_period o S hn hm he).mpr hx,⟨x,hm,he⟩,?_⟩
  rintro ⟨y,_,hy'⟩
  have he' : (2:A)^h*y=x := o.inj (by rw [map_mul,map_pow,map_ofNat,
    show o.i y=z from hy',← he])
  have hh : ((2^k:ℕ):ZMod (2^h))=0 := by
    have hw : ((2:ZMod (2^h))^h)=0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^h)
    rw [← hyP,← he',map_mul,map_pow,map_ofNat,hw,zero_mul]
  have hg := (CharP.cast_eq_zero_iff (ZMod (2^h)) (2^h) _).mp hh
  exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) hk) hg

theorem sharp (hn : N=2^h*Q) (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u) (k : ℕ) :
    h≤k ↔ ∀ z : ℂ, ((N:ℂ)*z∈Image o (level π (H o S.e I k u)) ∧
      (2:ℂ)^h*z∈Lat o S.e I u k) ↔ z∈Lat o S.e I u (k-h) := by
  constructor
  · intro hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm h m,Nat.add_sub_cancel]
    exact period_iff o S hn hd hi hu m
  intro he
  by_contra! hn'
  obtain ⟨z,hz,ht,hb⟩ := outside o S hn hd hi u hn'
  obtain ⟨x,hx,hx'⟩ := (he z).mp ⟨hz,ht⟩
  exact hb ⟨x,hx.1,hx'⟩

end DotsCurve.Center.Receiver.CM.Head
#print axioms DotsCurve.Center.Receiver.CM.Head.two_sides
#print axioms DotsCurve.Center.Receiver.CM.Head.factor
#print axioms DotsCurve.Center.Receiver.CM.Head.diagram
#print axioms DotsCurve.Center.Receiver.CM.Head.kernel
#print axioms DotsCurve.Center.Receiver.CM.Head.outside
#print axioms DotsCurve.Center.Receiver.CM.Head.sharp