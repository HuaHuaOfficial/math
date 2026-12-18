import AstraOneFiniteKernel

/-! Killing the chosen switch with an explicit continuous power
of the dyadic coordinate, without any divisibility assumption on its image. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

variable {B : Type*} [CommGroup B] {z : B} {n : ℕ}

def ofPower (hz : z^(2^n:ℕ)=1) : Digit n →* B where
  toFun x := z^x.toAdd.val
  map_one' := by
    change z^(0:ZMod (2^n)).val=1
    rw [ZMod.val_zero,pow_zero]
  map_mul' a b := by
    rw [←pow_add]
    have he : (a*b).toAdd.val ≡ a.toAdd.val+b.toAdd.val [MOD 2^n] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      rfl
    have ho := isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n,by positivity,hz⟩
    exact ho.pow_eq_pow_iff_modEq.mpr (he.of_dvd (orderOf_dvd_of_pow_eq_one hz))

theorem ofPower_one (hz : z^(2^n:ℕ)=1) :
    ofPower hz (Multiplicative.ofAdd 1)=z := by
  change z^(1:ZMod (2^n)).val=z
  rw [←Nat.cast_one (R:=ZMod (2^n)),ZMod.val_natCast]
  have ho := isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n,by positivity,hz⟩
  exact (ho.pow_eq_pow_iff_modEq.mpr ((Nat.mod_modEq 1 (2^n)).of_dvd
    (orderOf_dvd_of_pow_eq_one hz))).trans (pow_one _)

variable {H : Subgroup GI} [TopologicalSpace B] [DiscreteTopology B]
  {f g : H →* B}

theorem Anti.quotient (hf : Anti f) (hg : Anti g) : Anti (f/g) := by
  refine ⟨hf.1.div' hg.1,?_,?_⟩
  · intro x hx
    rw [MonoidHom.div_apply,hf.2.1 x hx,hg.2.1 x hx,div_one]
  intro u hu x y he
  rw [MonoidHom.div_apply,MonoidHom.div_apply,hf.2.2 u hu x y he,hg.2.2 u hu x y he]
  simp [div_eq_mul_inv,mul_comm]

theorem Anti.residue {θ : H →* Dyadic} (hc : Reversed θ) (n : ℕ) :
    Anti ((shave n).comp θ) :=
  (show Anti θ from hc).comp _ (shave_cont n)

namespace OneSide
variable {d : ℕ} {δ ω : ZI} [hn : (base δ).Normal] (A : OneSide δ ω)

omit [DiscreteTopology B] in
theorem calibrated (hr : δ^2= -(d:ZI)) (hz : z^(2^n:ℕ)=1) :
    ∃ p : base δ →* B, Anti p ∧ p A.g=z ∧
      ∀ x, shave n (A.character x)=1 → p x=1 := by
  obtain ⟨u,hu⟩ := A.unit_of_flip hr A.g A.gz
  let T := (scale (u⁻¹).val).comp A.character
  have he : T A.g=Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    change (u⁻¹).val*(A.character A.g).toAdd=1
    rw [←hu,Units.inv_mul]
  let p := (ofPower hz).comp ((shave n).comp T)
  have hp : Anti p := (Anti.residue ((A.direction hr).scaled (u⁻¹).val) n).comp
    _ continuous_of_discreteTopology
  refine ⟨p,hp,?_,?_⟩
  · change ofPower hz (shave n (T A.g))=_
    rw [he,shave_one,ofPower_one]
  intro x hx
  have hv : shave n (T x)=1 := (shave_scale u⁻¹ n _).mpr hx
  change ofPower hz (shave n (T x))=1
  rw [hv,map_one]

theorem finite_annihilator [Finite B] (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {φ : base δ →* B} (hc : Anti φ) (hp : ∀ y : B, y^(2^n:ℕ)=1)
    {x : base δ} (hx : x.val • A.i=A.i) (hv : shave n (A.character x)=1) :
    φ x=1 := by
  obtain ⟨p,hp',he,ht⟩ := A.calibrated hr (hp (φ A.g))
  have hg : (φ/p) A.g=1 := by rw [MonoidHom.div_apply,he,div_self']
  have h := A.switch_kernel hd hm hr (hc.quotient hp') (fun _ => hp _) hg hx
  rwa [MonoidHom.div_apply,ht _ hv,div_one] at h

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.ofPower_one
#print axioms G5.AstraOnePlace.OneSide.finite_annihilator
