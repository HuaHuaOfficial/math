import ReceiverVertical

/-! The level projection survives all split neighbours of good degree.
Both the source and target of each level-N pair transform by the same
line (horizontal or descending). -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
variable {A : Type} [CommRing A] {q N : ℕ} {I : Ideal A}
variable (πN : A →+* ZMod N)

def level (L : AddSubgroup A) : AddSubgroup A :=
  L ⊓ (RingHom.ker πN).toAddSubgroup

def covered (L : AddSubgroup A) : Prop :=
  ∀ u : ZMod N, ∃ x ∈ L, πN x = u

theorem cover_old (h : Clean I N) : covered πN I.toAddSubgroup := by
  intro u
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective u
  obtain ⟨x,hx,hx'⟩ := h.residue πN
  exact ⟨a*x,I.mul_mem_left _ hx,by rw [map_mul,map_intCast,hx',ha,mul_one]⟩

theorem level_clean (h : Clean I q) (hn : q.Coprime N) :
    Clean (I ⊓ RingHom.ker πN) q := by
  have hc : IsCoprime (N:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa using hn.symm
  have hc' : IsCoprime (N:A) (q:A) := by simpa using hc.map (Int.castRingHom A)
  have hJ : Clean (Ideal.span {(N:A)}) q :=
    Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc')
  have hle : I*Ideal.span {(N:A)} ≤ I ⊓ RingHom.ker πN := by
    exact le_inf Ideal.mul_le_left (Ideal.mul_le_right.trans
      (Ideal.span_le.mpr (by simp)))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  exact top_unique ((h.mul_left hJ).sup_eq.ge.trans (sup_le_sup_right hle _))

namespace Split
variable (e : Split A q)

theorem cover_neighbour (h : Clean I N) (hn : q.Coprime N) (d : Option (ZMod q)) :
    covered πN (e.sublat I d) := by
  intro u
  obtain ⟨x,hx,hx'⟩ := cover_old πN h ((q:ZMod N)⁻¹*u)
  have hq : (q:A)*x ∈ I := I.mul_mem_left _ hx
  refine ⟨q*x,?_,?_⟩
  · cases d <;> simp [hq]
  rw [map_mul,map_natCast,hx',← mul_assoc,ZMod.coe_mul_inv_eq_one _ hn,one_mul]

theorem same_line (d : Option (ZMod q)) :
    level πN (e.sublat I d) = e.sublat (I ⊓ RingHom.ker πN) d := by
  ext a
  cases d <;> simp [level,and_assoc,and_left_comm,and_comm]

end Split

variable {p : ℕ} {f : Form p N} (o : Oriented A f)

def isogeny (L : AddSubgroup A) :
    (ℂ ⧸ (level πN L).map o.i.toAddMonoidHom) →+ (ℂ ⧸ L.map o.i.toAddMonoidHom) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ)
    (AddSubgroup.map_mono (show level πN L ≤ L from inf_le_left))

theorem onto (L : AddSubgroup A) : Function.Surjective (isogeny πN o L) := by
  intro x
  exact QuotientAddGroup.induction_on x fun z => ⟨QuotientAddGroup.mk z,rfl⟩

theorem exact_level {L : AddSubgroup A} (h : covered πN L) :
    Nonempty (ZMod N ≃+ (isogeny πN o L).ker) := by
  let src := (level πN L).map o.i.toAddMonoidHom
  let g := (QuotientAddGroup.mk' src).comp (o.i.toAddMonoidHom.comp L.subtype)
  let r := πN.toAddMonoidHom.comp L.subtype
  have hr : Function.Surjective r := by
    intro u
    obtain ⟨x,hx,hx'⟩ := h u
    exact ⟨⟨x,hx⟩,hx'⟩
  have he : r.ker = g.ker := by
    ext x
    change πN x = 0 ↔ ((o.i x:ℂ) : ℂ ⧸ src) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · exact fun hx => ⟨x,⟨x.property,hx⟩,rfl⟩
    rintro ⟨y,hy,hy'⟩
    exact (congrArg πN (o.inj hy')).symm.trans hy.2
  have hk : g.range = (isogeny πN o L).ker := by
    ext z
    induction z using QuotientAddGroup.induction_on with
    | _ z =>
      change (∃ x : L, ((o.i x:ℂ) : ℂ ⧸ src) = (z : ℂ ⧸ src)) ↔
        (z : ℂ ⧸ L.map o.i.toAddMonoidHom) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨x,hx⟩
        have hu : o.i x ∈ L.map o.i.toAddMonoidHom := ⟨x,x.property,rfl⟩
        have hv : src ≤ L.map o.i.toAddMonoidHom :=
          AddSubgroup.map_mono (show level πN L ≤ L from inf_le_left)
        exact sub_sub_cancel (o.i x) z ▸
          (L.map o.i.toAddMonoidHom).sub_mem hu
            (hv ((QuotientAddGroup.eq_iff_sub_mem).mp hx))
      rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [← hk]
  have e := QuotientAddGroup.quotientKerEquivOfSurjective r hr
  exact ⟨(e.symm.trans (QuotientAddGroup.quotientAddEquivOfEq he)).trans
    (QuotientAddGroup.quotientKerEquivRange g)⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.level_clean
#print axioms DotsCurve.Center.Receiver.CM.Split.cover_neighbour
#print axioms DotsCurve.Center.Receiver.CM.Split.same_line
#print axioms DotsCurve.Center.Receiver.CM.exact_level