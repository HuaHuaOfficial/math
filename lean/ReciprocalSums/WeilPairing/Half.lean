import ReciprocalSums.WeilPairing.Rotate
import ReciprocalSums.Arithmetic.Coboundary

/-! A scalar phase suffices for the dyadic H⁰ bound. Both orientations
give the same half-turn. In particular no division by 2^d occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame Clock
open scoped Classical
variable {d e h q:ℕ} {V:Type} [CommRing V] {m:ℚ_[2]}

theorem fixed_scalar (hm:m≠0) (hl:m≠1) {ζ:V} (w:V)
    (hζ:ζ^(2^d:ℕ)= -1)
    {b:Γ ℚ_[2]→Circle d} {t:Γ ℚ_[2]→ℕ} (g:Γ ℚ_[2])
    (hb:b (g*g)=2^d) (ht:t (g*g)=0)
    (F:V→+Geom m) (he:∀x:V,(2:ℕ)^e • F x=0)
    (hf:∀x:V,act m (g*g) (F (w^(t (g*g))*ζ^(b (g*g)).val*x))=F x)
    (x:V) : (2:ℕ) • F x=0:=by
  let r:AddAut (Geom m):={
    toFun:=act m g
    invFun:=act m g⁻¹
    left_inv:=fun y=>by rw [←act_mul,inv_mul_cancel,act_one]
    right_inv:=fun y=>by rw [←act_mul,mul_inv_cancel,act_one]
    map_add':=fun x y=>map_add (actHom m g) x y }
  have hr (y:Geom m) (hy:(2:ℕ) • y=0):r y=y:=
    geom_fixed_of_two hm hl y ((two_smul ℕ _).symm.trans hy) g
  apply Ribbon.odd_order hr (he x)
  have h:=hf x
  have hv:((2:Circle d)^d).val=(2:ℕ)^d:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      ZMod.val_natCast_of_lt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (Nat.lt_succ_self d))
  rw [ht,hb,pow_zero,one_mul,hv,hζ,neg_one_mul,map_neg,act_mul] at h
  change r (r (-F x))=F x at h
  rw [map_neg,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

theorem fixed_signed (hm:m≠0) (hl:m≠1) {ζ:V} (w:V)
    (hζ:ζ^(2^d:ℕ)= -1)
    {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:H→*ReciprocalSums.OnePlace.Digit h} {s:H} (a:GI)
    (hθ:Visible H S θ) (ho:¬2∣q) (hψ:Signed q s ψ) (hd:1≤d)
    {b:Γ ℚ_[2]→Circle d} {t:Γ ℚ_[2]→ℕ}
    (hb:∀g:Γ ℚ_[2],atVertex 2 a g∈H →
      b g=phase θ d (atVertex 2 a g) ∨ b g= -phase θ d (atVertex 2 a g))
    (ht:∀g:Γ ℚ_[2],∀u:H,atVertex 2 a g=u.val→ψ u=1→t g=0)
    (F:V→+Geom m) (he:∀x:V,(2:ℕ)^e • F x=0)
    (hf:∀g:Γ ℚ_[2],atVertex 2 a g∈H →
      ∀x:V,act m g (F (w^(t g)*ζ^(b g).val*x))=F x) :
    ∀x:V,(2:ℕ) • F x=0:=by
  obtain ⟨g,u,hu,hg,hs⟩:=half_two a hθ ho hψ hd
  have hu':atVertex 2 a (g*g)=(u*u).val:=by rw [map_mul,hu];rfl
  have hh:atVertex 2 a (g*g)∈H:=by rw [hu'];exact (u*u).property
  have hp:b (g*g)=2^d:=by
    rcases hb (g*g) hh with h|h
    · exact h.trans hg
    rw [h,hg]
    exact (neg_eq_iff_add_eq_zero.mpr (Ribbon.twice d))
  have hz:=ht (g*g) (u*u) hu' (by rw [map_mul,hs,one_mul])
  exact fixed_scalar hm hl w hζ g hp hz F he (hf _ hh)

end ReciprocalSums.WeilPairing.Moving
end
