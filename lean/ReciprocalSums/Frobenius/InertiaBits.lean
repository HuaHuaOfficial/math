import ReciprocalSums.Frobenius.InertiaCongruence
import ReciprocalSums.Frobenius.InertiaPrime
import ReciprocalSums.TameSymbols.Conjugation

/-! The fixed base, norm-two generator, ramified root and tame
    radicals all descend through the same prime field map. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction Filter ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols
open scoped Classical Pointwise Topology
/-- The same residue map witnessing the absolute Frobenius condition
    also induces the chosen prime of the quadratic ring. -/
def LiesAbove {A : Type*} [CommRing A] {r : ℕ} (e : A →+* ZI)
    (f : A →+* ZMod r) (σ : GI) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : CharP k r) (ρ : ZI →+* k),
    (∀ z, ρ (σ • z)=ρ z^r) ∧ ∀ x, ZMod.castHom (dvd_refl r) k (f x)=ρ (e x)

variable {d n : ℕ} {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {δ α : A} (e : A →+* ZI)

theorem base_action (hd : d.Prime) (hδ : δ^2= -(d:A)) (σ : GI)
    (hσ : σ ∈ base (e δ)) (x : A) : σ • e x=e x := by
  obtain ⟨b,_,hx,_⟩ := coordinates hd hδ x
  have he := congrArg e hx
  rw [map_mul,map_ofNat,map_add,map_mul,map_intCast,map_intCast] at he
  let g := MulSemiringAction.toRingHom GI ZI σ
  have hh := congrArg g he
  rw [map_mul,map_ofNat,map_add,map_intCast,map_mul,map_intCast,
    show g (e δ)=e δ from hσ,←he] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ZI)≠0) hh

omit [IsDomain A] [CharZero A] in
theorem divides_two (hn : Algebra.norm ℤ α=2^n) : α∣(2:A)^n := by
  have h := norm_identity α
  rw [hn,Int.cast_pow,Int.cast_ofNat] at h
  exact ⟨_,h.symm⟩

variable {w t : ZI} {τ : GI} {S : Finset ℕ} {p : ℕ → ℕ} {u g : ℕ → GI}
  (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Signs (e δ) w t S (u i))
  (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ))
include hp hu hg

theorem selected_bits (hd : d.Prime) (hδ : δ^2= -(d:A)) (hw : w^2=e δ)
    (ht : t^4=2) (hn : Algebra.norm ℤ α=2^n) (hS : ∀ q ∈ S, Tested d q) :
    ∀ᶠ i in atTop, ∃ f : A →+* ZMod (p i), LiesAbove e f (g i) ∧
      ¬IsSquare (f δ) ∧ IsSquare (f α) ∧
      (∃ a : ZMod (p i), a^2=2 ∧ ¬IsSquare a) ∧ ∀ q ∈ S, ¬IsSquare (q:ZMod (p i)) := by
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) (e α)
  have hfv : base (e δ) ≤ stabilizer GI (v^2) := by
    rw [hv]
    exact fun σ hσ => base_action e hd hδ σ hσ α
  have hvd : v^2∣(2:ZI)^n := by
    rw [hv,←map_ofNat e 2,←map_pow]
    exact map_dvd e (divides_two hn)
  have hall : ∀ᶠ i in atTop, ∀ q ∈ S, ¬IsSquare (q:ZMod (p i)) :=
    (eventually_all_finset S).mpr (fun q hq => flips_rational hp hu hg hq (hS q hq).1.pos)
  filter_upwards [hall,fixed_base hp hu hg,fixed_dyadic_root hp hu hg hfv hvd,
    same_residue hu hg w,same_residue hu hg t,eventually_ge_atTop d,eventually_ge_atTop 2]
    with i hq hb hv' hw' ht' hd' h2
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨k,hk,hc,ρ,hρ⟩ := (hp i).2.2.1.field
  obtain ⟨f,hf⟩ := fixed_ring ρ hρ e (base_action e hd hδ _ hb)
  have hpd : ¬p i∣d := fun h => not_le_of_gt
    (hd'.trans_lt (hp i).2.1) (Nat.le_of_dvd hd.pos h)
  have hp2 : ¬p i∣2 := fun h => not_le_of_gt
    (h2.trans_lt (hp i).2.1) (Nat.le_of_dvd (by decide) h)
  refine ⟨f,⟨k,hk,hc,ρ,hρ,hf⟩,nonsquare ρ hρ hp2 (hw'.trans (hp i).2.2.2.ramified) ?_ ?_,
    fixed_square ρ hρ hv' ?_,quartic_bit ρ hρ hp2 ht (ht'.trans (hp i).2.2.2.tame),hq⟩
  · rw [hf,←map_pow,hw]
  · intro h
    have he := congrArg f hδ
    rw [map_pow,h,zero_pow (by decide : 2≠0),map_neg,map_natCast,eq_neg_iff_add_eq_zero,
      zero_add] at he
    exact hpd ((CharP.cast_eq_zero_iff _ (p i) d).mp he)
  · rw [hf,←map_pow,hv]

end ReciprocalSums.Frobenius
