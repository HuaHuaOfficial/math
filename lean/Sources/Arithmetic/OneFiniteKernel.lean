import AstraOneFiniteAnti

/-! The residual finite direction has order at most two. This
is where the quartic obstruction is needed for finite characters. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate Subgroup
open scoped Classical Topology

def narrow {k n : ℕ} (h : n≤k) : Digit k →* Digit n :=
  (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^n))).toAddMonoidHom.toMultiplicative

theorem narrow_one {k n : ℕ} (h : n≤k) :
    narrow h (Multiplicative.ofAdd 1)=Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (map_one (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^n))))

namespace OneSide
variable {δ ω : ZI} {d n : ℕ} [hn : (base δ).Normal] (A : OneSide δ ω)

theorem no_fourth_turn (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {φ : base δ →* Digit 2} (hc : Anti φ) (hg : φ A.g=1)
    {t : base δ} (ht : φ t=Multiplicative.ofAdd 1) : False := by
  let η := (narrow (by decide : 1≤2)).comp φ
  have he : Anti η := hc.comp _ continuous_of_discreteTopology
  have hg' : η A.g=1 := by
    change narrow (by decide : 1≤2) (φ A.g)=1
    rw [hg,map_one]
  have ht' : η t=Multiplicative.ofAdd 1 := by
    change narrow (by decide : 1≤2) (φ t)=_
    rw [ht,narrow_one]
  have hn : η≠1 := by
    intro h
    rw [h,MonoidHom.one_apply] at ht'
    exact (by decide : (1:Bit)≠Multiplicative.ofAdd 1) ht'
  have hb := (A.anti_bit hd hr he hg').resolve_left hn
  exact RootQuartic.no_gaussian_lift hd hm hr A.i_sq φ hc.1 (fun x => hb x)

variable {B : Type*} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {f : base δ →* B}

theorem switch_kernel (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    (hc : Anti f) (hp : ∀ x, f x^(2^n:ℕ)=1) (hg : f A.g=1)
    {x : base δ} (hx : x.val • A.i=A.i) : f x=1 := by
  obtain ⟨t,ht⟩ := A.gaussian_turn hm hr
  have hz := A.image_generator hd hr hc hp hg ht
  have hc' : Nat.card f.range∣2^n := by
    rw [←orderOf_eq_card_of_forall_mem_zpowers hz]
    exact orderOf_dvd_of_pow_eq_one (range_power hp _)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc'
  let e := (zmodMulEquivOfGenerator hz hk).symm
  let φ : base δ →* Digit k := e.toMonoidHom.comp f.rangeRestrict
  have hφ : Anti φ := hc.asRange.comp e.toMonoidHom continuous_of_discreteTopology
  have htφ : φ t=Multiplicative.ofAdd 1 := zmodMulEquivOfGenerator_symm_apply_generator hz hk
  have hgφ : φ A.g=1 := by
    change e (f.rangeRestrict A.g)=1
    rw [show f.rangeRestrict A.g=1 from Subtype.ext hg,map_one]
  suffices hs : φ x=1 by
    have hy := e.injective (show e (f.rangeRestrict x)=e 1 from hs.trans (map_one _).symm)
    exact congrArg Subtype.val hy
  cases k with
  | zero => exact (by decide : ∀ y : Digit 0, y=1) _
  | succ k =>
    cases k with
    | zero =>
      rcases A.anti_bit hd hr hφ hgφ with h|h
      · exact DFunLike.congr_fun h x
      exact (h x).mpr hx
    | succ k =>
      let p : Digit (k+2) →* Digit 2 := narrow (by omega)
      apply False.elim
      apply A.no_fourth_turn hd hm hr (hφ.comp p continuous_of_discreteTopology)
        (by rw [MonoidHom.comp_apply,hgφ,map_one]) (t:=t)
      rw [MonoidHom.comp_apply,htφ]
      exact narrow_one _

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.no_fourth_turn
#print axioms G5.AstraOnePlace.OneSide.switch_kernel
