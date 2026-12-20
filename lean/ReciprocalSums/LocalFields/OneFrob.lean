import ReciprocalSums.LocalFields.OneBeta
import ReciprocalSums.Frobenius.InertiaPrime

/-! A Frobenius at an odd rational prime cannot be trivial in
the quartic quotient when the two specified residue signs differ. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

variable {d q : ℕ} [Fact q.Prime] {δ ω y z : ZI} {a b : ℤ}

theorem residue_square {k : Type*} [Field k] [CharP k q]
    (ρ : ZI →+* k) {σ : GI} (hρ : ∀ x, ρ (σ • x)=ρ x^q)
    (hq : ¬q∣2) (hz : σ • z^2=z^2)
    {t : ZMod q} (ht : ZMod.castHom (dvd_refl q) k t=(ρ z)^2)
    (hn : t≠0) : σ • z=z ↔ IsSquare t := by
  refine ⟨fun h => fixed_square ρ hρ h ht,fun h => ?_⟩
  rw [i_pow] at hz
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right (fun e => nonsquare ρ hρ hq e ht hn h)

def Opposed (q : ℕ) (a b : ℤ) : Prop :=
  ∀ t : ZMod q, t^2=2 →
    (a:ZMod q)+b*t≠0 ∧ (IsSquare ((a:ZMod q)+b*t) ↔ ¬IsSquare (2+t))

theorem OneSide.frob_nonzero [hn : (base δ).Normal] (A : OneSide δ ω)
    (P : PrimaryPair d a b δ ω y) (hq : ¬q∣2) (hs : Opposed q a b)
    (g : base δ) (hf : AbsoluteFrob q g.val) :
    shave 2 (A.character g)≠1 := by
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (2+A.z)
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) ((a:ZI)+b*A.z)
  intro he
  obtain ⟨hg,hh⟩ := (A.second_beta P hw hv g).mp he
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hf.field
  obtain ⟨t,ht⟩ := ReciprocalSums.Selmer.fixed_of_frobenius (show ρ A.z^q=ρ A.z by rw [←hρ,hg])
  have ht2 : t^2=2 := by
    apply (ZMod.castHom (dvd_refl q) k).injective
    rw [map_pow,ht,←map_pow,A.z_sq,map_ofNat,map_ofNat]
  have ht0 : (2:ZMod q)+t≠0 := by
    have h₂ : (2:ZMod q)≠0 := by
      simpa using mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp hq
    intro e
    apply h₂
    linear_combination (2-t)*e + ht2
  obtain ⟨hb,hs'⟩ := hs t ht2
  have h₁ : g.val • w=w ↔ IsSquare (2+t) := by
    apply residue_square ρ hρ hq _ _ ht0
    · rw [hw,smul_add,show g.val • (2:ZI)=2 from i_nat _ 2,hg]
    rw [map_add,map_ofNat,ht,←map_pow,hw,map_add,map_ofNat]
  have h₂ : g.val • v=v ↔ IsSquare ((a:ZMod q)+b*t) := by
    apply residue_square ρ hρ hq _ _ hb
    · rw [hv,smul_add,i_int,i_mul,i_int,hg]
    rw [map_add,map_intCast,map_mul,map_intCast,ht,←map_pow,hv,map_add,map_intCast,map_mul,map_intCast]
  have hbad := h₁.symm.trans (hh.trans (h₂.trans hs'))
  tauto

end ReciprocalSums.OnePlace
