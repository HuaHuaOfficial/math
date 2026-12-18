import ReceiverAtTwo
import ReceiverPairs

/-! The normalized dyadic quotient. Starting with any ideal I prime
to N (with 2 | N), the n-step pair has source 2^n I and target
I * (conjugate of w)^n. Scaling both down by 2^n recovers source I.
The quotient is cyclic of the exact order 2^n for EVERY n. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraQuadraticOrder Ideal
open scoped Classical nonZeroDivisors

namespace Pull
variable {A : Type} [CommRing A] {N N₀ : ℕ} (πN : A →+* ZMod N) {p : ℕ} {f : Form p N₀} (o : Oriented A f)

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

end Pull

namespace DyadicAt
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π)

def quotientIdeal (I : Ideal A) (n : ℕ) : Ideal A := I * dyadic (1-S.ω)^n
def projection (n : ℕ) : A →+* ZMod (2^n) := (PadicInt.toZModPow n).comp S.e

omit [CharZero A] in
theorem covers {I : Ideal A} (hi : Clean I N) (hd : 2 ∣ N) (n : ℕ) :
    IsCoprime (S.quotientIdeal I n) (RingHom.ker (S.projection n)) := by
  have h₁ : IsCoprime I (dyadic S.ω) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    apply (hi.smaller hd).sup_eq.ge.trans
    apply sup_le_sup_left
    simpa using (show Ideal.span {(2:A)} ≤ dyadic S.ω from le_sup_left)
  have h₂ : IsCoprime (dyadic (1-S.ω)) (dyadic S.ω) :=
    (Ideal.isCoprime_iff_sup_eq.mpr (dyadic_sup _)).symm
  rw [projection,← S.place]
  exact (h₁.pow_right).mul_left (h₂.pow_left.pow_right)

theorem quotient_level {I : Ideal A} (hi : Clean I N) (hd : 2 ∣ N) (hm : p%8=7)
    (n : ℕ) : CM.level (S.projection n) (S.quotientIdeal I n).toAddSubgroup =
        scale ((2:A)^n) I.toAddSubgroup := by
  have hm' := dyadic_mul (omega_even hm S.root S.half)
  have hh : (S.quotientIdeal I n)*(RingHom.ker (S.projection n)) =
      Ideal.span {(2:A)^n}*I := by
    rw [quotientIdeal,projection,← S.place,mul_assoc,mul_comm (dyadic (1-S.ω)^n),
      ← mul_pow,hm',span_singleton_pow,mul_comm]
  rw [scale_ideal,← hh,Ideal.mul_eq_inf_of_isCoprime (S.covers hi hd n)]
  rfl

omit [CharZero A] in
theorem exact_quotient (o : Oriented A f) {I : Ideal A} (hi : Clean I N) (hd : 2 ∣ N)
    (n : ℕ) : Nonempty (ZMod (2^n) ≃+
      (Pull.isogeny (S.projection n) o (S.quotientIdeal I n).toAddSubgroup).ker) := by
  apply Pull.exact_level
  intro a
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective a
  obtain ⟨x,hx,w,hw,hxw⟩ := (S.covers hi hd n).exists
  have he : S.projection n x = 1 := by
    have ht := congrArg (S.projection n) hxw
    rw [map_add,RingHom.mem_ker.mp hw,add_zero,map_one] at ht
    exact ht
  exact ⟨y*x,(S.quotientIdeal I n).mul_mem_left _ hx,by
    rw [map_mul,map_intCast,he,mul_one,hy]⟩

end DyadicAt
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.DyadicAt.quotient_level
#print axioms DotsCurve.Center.Receiver.CM.DyadicAt.exact_quotient