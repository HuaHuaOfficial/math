import ReciprocalSums.Frobenius.InertiaCast
import ReciprocalSums.Frobenius.InertiaSign

/-! A rational prime field reduction of the underlying quadratic ring
    at a split Frobenius. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical
variable {A : Type*} [CommRing A] {k : Type*} [Field k] {p : ℕ}
  [Fact p.Prime] [CharP k p] {σ : GI} (ρ : ZI →+* k) (hρ : ∀ z, ρ (σ • z)=ρ z^p)

include hρ in
theorem fixed_square {x : ZI} (hx : σ • x=x) {y : ZMod p}
    (hy : ZMod.castHom (dvd_refl p) k y=(ρ x)^2) : IsSquare y := by
  have hh := hρ x
  rw [hx] at hh
  obtain ⟨z,hz⟩ := ReciprocalSums.Selmer.fixed_of_frobenius hh.symm
  refine ⟨z,(ZMod.castHom (dvd_refl p) k).injective ?_⟩
  rw [hy,map_mul,hz,sq]

theorem to_prime_field (f : A →+* k) (h : ∀ a, (f a)^p=f a) :
    ∃ θ : A →+* ZMod p, ∀ a, ZMod.castHom (dvd_refl p) k (θ a)=f a := by
  choose θ hθ using fun a => ReciprocalSums.Selmer.fixed_of_frobenius (h a)
  let j := ZMod.castHom (dvd_refl p) k
  refine ⟨{
    toFun := θ
    map_one' := j.injective ?_
    map_zero' := j.injective ?_
    map_add' := fun a b => j.injective ?_
    map_mul' := fun a b => j.injective ?_ },hθ⟩ <;>
      simp only [j,hθ,map_one,map_zero,map_add,map_mul]

include hρ in
theorem fixed_ring (e : A →+* ZI) (h : ∀ a, σ • e a=e a) :
    ∃ θ : A →+* ZMod p, ∀ a, ZMod.castHom (dvd_refl p) k (θ a)=ρ (e a) := by
  apply to_prime_field (ρ.comp e)
  intro a
  rw [RingHom.comp_apply,←hρ,h]

include hρ in
theorem quartic_bit (hp : ¬p∣2) {t : ZI} (ht : t^4=2) (he : σ • t= -t) :
    ∃ a : ZMod p, a^2=2 ∧ ¬IsSquare a := by
  have hf : (ρ (t^2))^p=ρ (t^2) := by rw [←hρ,i_pow,he,neg_sq]
  obtain ⟨a,ha⟩ := ReciprocalSums.Selmer.fixed_of_frobenius hf
  have hh : a^2=2 := by
    apply (ZMod.castHom (dvd_refl p) k).injective
    rw [map_pow,ha,←map_pow,←pow_mul,show 2*2=4 by rfl,ht,map_ofNat,map_ofNat]
  refine ⟨a,hh,nonsquare ρ hρ hp he ?_ ?_⟩
  · rw [ha,map_pow]
  · intro e
    have h2 : (2:ZMod p)≠0 := by simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hp
    exact h2 (by rw [←hh,e];ring)

end ReciprocalSums.Frobenius
