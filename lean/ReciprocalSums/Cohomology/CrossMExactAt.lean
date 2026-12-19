import ReciprocalSums.Cohomology.CrossMMirror
import ReciprocalSums.Cohomology.CrossMPriced
import ReciprocalSums.LevelStructures.CrossKDTicket
import ReciprocalSums.PrincipalSeries.Steady


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand Exact)
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V] {e n:ℕ} {b:Γ ℚ→I} {s:G₂→I}
    (M:Dial J V) (a:I→V) {X:Γ ℚ→I→Geom m₀ m₁} (hX:Thread (cutGroup χ) (-b) e X)
theorem exact_at (d:ℕ) (hd:d≤e) (c:V) (w:V→+Geom m₀ m₁)
    (hw:∀t,(2:ℕ)^d • w t=0) (l:Γ ℚ) (loc:G₂→cutGroup χ)
    (hloc:∀σ,(loc σ).val=twistedRes dyad l σ) (hs:∀σ,b (loc σ).val=s σ)
    (Y:Duo.Board (m₀:k₂) (m₁:k₂) s e)
    (hY:∀σ j,Triad.place m₀ m₁ dyad l (X (twistedRes dyad l σ) j) = Duo.shifted (m₀:k₂) (m₁:k₂) s Y.val σ j)
    (ha:Wave e a) (ht:Hand s) (hα:(m₀:k₂)≠0) (hm:(m₁:k₂)≠0) (h₁:(m₀:k₂)≠(m₁:k₂))
    (h:∀σ:G₂,∀t:V,(2:ℕ)^(e-d) • mirrorLedger M a hX 1 (loc σ) (c*t) =
      G5.CTSk.act (stable m₀ m₁) (loc σ).val (w (a (b (loc σ).val)*t)) - w t) :
    Exact (Duo.rotor hα hm h₁ ha ht) (Duo.Dial.source M a ((2:V)^(e-d)*c) Y) := by
  let G : V →+ Geom (m₀:k₂) (m₁:k₂) := (Triad.place m₀ m₁ dyad l).comp w
  have hG (v:V) : (2:ℕ)^e • G v = 0 := by
    change (2:ℕ)^e • Triad.place m₀ m₁ dyad l (w v) = _
    rw [←map_nsmul,←Nat.sub_add_cancel hd,pow_add,mul_smul,hw,smul_zero,map_zero]
    rfl
  let P : Duo.Tangent V (m₀:k₂) (m₁:k₂) e := AddMonoidHom.mk' (fun v => ⟨G v,hG v⟩)
    (fun v w => Subtype.ext (map_add G v w))
  refine ⟨P,fun σ => ?_⟩
  apply AddMonoidHom.ext
  intro t
  apply Subtype.ext
  have hold : twistedRes dyad l σ ∈ cutGroup χ := (hloc σ) ▸ (loc σ).property
  have hloc' : (⟨_,hold⟩:cutGroup χ)=loc σ := Subtype.ext (hloc σ).symm
  change (Duo.Dial.source M a ((2:V)^(e-d)*c) Y σ t).val =
    G5.CTSk.act (stable (m₀:k₂) (m₁:k₂)) σ (G (a (s σ)*t)) - G t
  have hmul : ((2:V)^(e-d)*c)*t = (2:ℕ)^(e-d) • (c*t) := by
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [←mirrorLedger_local M a hX _ l Y hY σ hold,hloc',mirrorLedger_scale,hmul,map_nsmul,h,hs,hloc,
    map_sub]
  exact congrArg (fun Q:Geom (m₀:k₂) (m₁:k₂) => Q-G t) (Triad.place_act dyad l σ (w (a (s σ)*t)))

theorem price_at (l:Γ ℚ) (loc:G₂→cutGroup χ)
    (hloc:∀σ,(loc σ).val=twistedRes dyad l σ) (hs:∀σ,b (loc σ).val=s σ)
    (Y:Duo.Board (m₀:k₂) (m₁:k₂) s e)
    (hY:∀σ j,Triad.place m₀ m₁ dyad l (X (twistedRes dyad l σ) j) = Duo.shifted (m₀:k₂) (m₁:k₂) s Y.val σ j)
    (ha:Wave e a) (ht:Hand s) (hα:(m₀:k₂)≠0) (hm:(m₁:k₂)≠0) (h₁:(m₀:k₂)≠(m₁:k₂))
    {z:V} (hd:Duo.Dial.Detected M hα hm h₁ ha ht n Y z) :
    PricedAt n e z loc (fun x => a (b x.val)) (mirrorLedger M a hX 1) := by
  obtain ⟨w,hw,hw'⟩:=hd
  intro d hd c v hv hb
  exact pay_slot M.b hd hw (hw' _ (exact_at M a hX d hd c v hv l loc hloc hs Y hY ha ht hα hm h₁ hb))


end ReciprocalSums.CrossPrime.Triad.Braid
end
