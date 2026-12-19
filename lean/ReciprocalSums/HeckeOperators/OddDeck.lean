import ReciprocalSums.KummerTheory.Descent
import ReciprocalSums.LocalOperators.Mooring

/-! Separate the odd part of the actual joint orbit of one geometric point
and its address. A different finite orbit is allowed at each address. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {b:Γ ℚ→I} {P:Geom m}

theorem orbit (hb:Motion (cutGroup χ) b) (hp:AbelianAt χ P) :
    ∃(J:Type) (_:CommGroup J) (_:Fintype J) (π:cutGroup χ→*J),
      Function.Surjective π ∧ ∀g, π g=1 ↔ b g.val=0 ∧ move m g P=P := by
  let V:Subgroup (cutGroup χ):={
    carrier:={g | b g.val=0 ∧ move m g P=P}
    one_mem':=⟨hb.id,move_one P⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      change b (g.val*f.val)=0 ∧ move m (g*f) P=P
      rw [hb.plus _ g.property _ f.property,hg,hf,add_zero,move_mul,ef,eg]
      exact ⟨rfl,rfl⟩
    inv_mem':=by
      rintro g ⟨he,eg⟩
      have hz:=hb.plus _ (g⁻¹).property _ g.property
      change b (g.val⁻¹*g.val)=_ at hz
      rw [inv_mul_cancel,hb.id,he,add_zero] at hz
      refine ⟨hz.symm,?_⟩
      change move m g⁻¹ P=P
      rw [←eg,←move_mul,inv_mul_cancel,move_one,eg] }
  have ho : IsOpen (V:Set (cutGroup χ)) := by
    apply V.isOpen_of_mem_nhds (g:=1)
    have hg:=hb.near.pre (continuous_subtype_val (p:=fun g=>g∈cutGroup χ))
    have hf : Tendsto (fun g:cutGroup χ=>g.val) (𝓝 1) (𝓝 (1:Γ ℚ)) :=
      continuous_subtype_val.tendsto (1:cutGroup χ)
    filter_upwards [hg 1,hf.eventually (act_stabilizer P)] with g h₁ h₂
    exact ⟨h₁.trans hb.id,h₂⟩
  let ψ : cutGroup χ →* Multiplicative I :=
    { toFun:=fun g=>Multiplicative.ofAdd (b g.val)
      map_one':=congrArg Multiplicative.ofAdd hb.id
      map_mul':=fun g f=>congrArg Multiplicative.ofAdd (hb.plus _ g.property _ f.property) }
  have hw (x y:cutGroup χ) : TateImage.word x y∈V := by
    have h:=word_mem x y
    exact ⟨congrArg Multiplicative.toAdd
      (show ψ (TateImage.word x y)=1 from Group.Abelianization.commutator_le_ker ψ h),
      hp _ ((commutator (cutGroup χ)).le_topologicalClosure h)⟩
  let _ : V.Normal := by
    constructor
    intro a ha g
    have ht:=V.mul_mem (hw g a) ha
    rw [show TateImage.word g a*a=g*a*g⁻¹ by unfold TateImage.word;group] at ht
    exact ht
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  let _ : Finite ((cutGroup χ) ⧸ V) := V.quotient_finite_of_isOpen ho
  let φ := QuotientGroup.mk' V
  have hs : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hk : φ.ker=V := QuotientGroup.ker_mk' _
  have hc (x y:(cutGroup χ) ⧸ V) : x*y=y*x := by
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    have ht := hw a b
    rw [←hk,MonoidHom.mem_ker,TateImage.word,map_mul,map_inv,map_mul,map_mul] at ht
    exact mul_inv_eq_one.mp ht
  let _ : CommGroup ((cutGroup χ) ⧸ V) :=
    { (inferInstance : Group ((cutGroup χ) ⧸ V)) with mul_comm:=hc }
  refine ⟨(cutGroup χ) ⧸ V,inferInstance,Fintype.ofFinite _,φ,hs,fun g=>?_⟩
  rw [←MonoidHom.mem_ker,hk]
  rfl

theorem odd_back {d e:ℕ} (hd:Odd d) {A:Type*} [AddCommGroup A] (x:A)
    (hx:(2:ℕ)^e • x=0) : Nat.gcdA d (2^e) • (d • x)=x := by
  have h:=Nat.gcd_eq_gcd_ab d (2^e)
  rw [((Nat.coprime_two_right.mpr hd).pow_right e).gcd_eq_one, Nat.cast_one] at h
  have h':=congrArg (fun t:ℤ => t • x) h
  simp only [one_smul,add_smul,mul_smul,natCast_zsmul] at h'
  rw [smul_comm d,smul_comm ((2:ℕ)^e),hx,smul_zero,add_zero] at h'
  exact h'.symm

theorem odd_split {J:Type} [CommGroup J] [Fintype J] :
    ∃(B:Type) (_:CommGroup B) (_:Finite B) (h:ℕ) (u:J→*B),
      Nat.card B=2^h ∧ Odd (Nat.card u.ker) := by
  obtain ⟨h,d,hd,he⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α:=J)).ne'
  let k:J→*J:=powMonoidHom d
  let u:=k.rangeRestrict
  have hp:IsPGroup 2 k.range:=by
    intro x
    obtain ⟨y,hy⟩:=x.property
    refine ⟨h,Subtype.ext ?_⟩
    change x.val^(2^h:ℕ)=(1:J)
    rw [←hy]
    change (y^d)^(2^h:ℕ)=1
    rw [←pow_mul,mul_comm,←he,pow_card_eq_one']
  obtain ⟨l,hl⟩:=IsPGroup.iff_card.mp hp
  refine ⟨k.range,inferInstance,inferInstance,l,u,hl,?_⟩
  apply Nat.not_even_iff_odd.mp
  intro hev
  rw [Nat.card_eq_fintype_card] at hev
  obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp hev)
  have hm:x^d=1:=by
    apply Subtype.ext
    have hu:=congrArg (fun z:k.range=>z.val) (show u x.val=1 from x.property)
    exact hu
  have hh:=orderOf_dvd_of_pow_eq_one hm
  rw [hx] at hh
  exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hh)

theorem odd_null {G:Type} [Group G] {h:ℕ} (hh:Nat.card G=2^h)
    {x:G} {d:ℕ} (hd:Odd d) (hx:x^d=1) : x=1 := by
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←((Nat.coprime_two_right.mpr hd).pow_right h).gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (hh ▸ orderOf_dvd_natCard x)

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
