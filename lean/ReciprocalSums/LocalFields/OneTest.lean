import ReciprocalSums.LocalFields.OneInvariant
import ReciprocalSums.LocalFields.OneReal
import ReciprocalSums.RayClassGroups.Transfer

/-! Restrict the arithmetic transfer to the rational quadratic tests.
A single element of the actual quadratic stabilizer detects all
characters with the one-place restriction. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open scoped Classical Topology
variable {δ ω : ZI} {d : ℕ} {c : GI}

theorem transfer_odd [hN : (base δ).Normal]
    (hr : δ^2= -(d:ZI)) (hc : c ∉ base δ) (hc₂ : c^2=1)
    {B : Type*} [CommGroup B] (φ : base δ →* B)
    (hi : ∀ i ∈ Localized (base δ) ω, φ i=1) :
    ∀ p : ℕ, p.Prime → ¬p∣2 → ∀ u : GI, AtInertia p u →
      transfer hc hc₂ (fun _ h => outside_mul hr hc h) φ u = 1 := by
  intro p _ hp u hu
  by_cases he : u ∈ base δ
  · rw [transfer_in _ _ _ _ he]
    have hm : Away ω (c*u*c⁻¹) := by
      simpa using away_conj (away_odd hp hu (c⁻¹ • ω)) c
    exact (congrArg₂ (·*·) (hi ⟨_,he⟩ (away_odd hp hu ω))
      (hi ⟨_,hN.conj_mem _ he c⟩ hm)).trans (one_mul _)
  have hh : u^2 ∈ base δ := by rw [sq];exact outside_mul hr he he
  rw [transfer_out _ _ _ _ he hh]
  exact hi _ (away_odd hp hu.sq ω)

theorem local_test [hN : (base δ).Normal] (hd : d.Prime) (hd2 : ¬d∣2)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (ha : (2:ZI) ∣ ω*(1-ω))
    (hc : c ∉ base δ) (hc₂ : c^2=1)
    (i z : ZI) (hi : i^2= -1) (hz : z^2=2) (hci : c • i= -i)
    (g : base δ) (hgz : g.val • z= -z) (hgi : g.val • i=i) :
    TestAt (Localized (base δ) ω) (g*adj _ c g) := by
  intro φ hφ hu hs
  let h₂ := fun (u : GI) (h : u ∉ base δ) => outside_mul hr hc h
  let ψ := transfer hc hc₂ h₂ φ
  have hψ : Continuous ψ := transfer_continuous hc hc₂ h₂ φ (base_open δ) hφ
  have hψg : ψ g.val=1 := by
    rw [show ψ = transfer hc hc₂ h₂ φ from rfl,transfer_in _ _ _ _ g.property]
    rw [map_mul] at hs
    exact hs
  have h₀ := G5.RootChar.odd_tests_trivial ψ hψ (transfer_odd hr hc hc₂ φ hu)
    c g.val i z hi hz hci (transfer_c _ _ _ _) hgz hgi hψg
  apply invariant_trivial hd hd2 hr hw ha φ hφ hu
  intro u hou x hx
  have he := h₀ x.val
  rw [show ψ = transfer hc hc₂ h₂ φ from rfl,transfer_any _ _ _ _ x.property hou] at he
  apply mul_left_cancel (a:=φ x)
  exact he.trans (by rw [←sq,bit_sq])

end ReciprocalSums.OnePlace
