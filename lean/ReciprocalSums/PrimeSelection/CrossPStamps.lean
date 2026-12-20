import ReciprocalSums.PrimeSelection.CrossPScaleRows
import ReciprocalSums.PrimeSelection.CrossPLanding
import ReciprocalSums.ModularForms.CrossHDirect
import ReciprocalSums.LevelStructures.CrossKStart
import ReciprocalSums.LocalRamification.RamTracks

/-! A polynomial pair for the adjusted offset α/(x-α). Its two
coordinates are integral polynomials even for nonintegral α. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Tate.DyadicMarker CM.Return CM.Return.Landing
open CM.AxisPair CM.AxisPair.Hilbert CM.AxisPair.Facing
open CM.Dyadic CM.Velu CM.QSeries CM.QSeries.Quay CM.QSeries.Jet
open Tube Tube.WireLog Filter UpperHalfPlane WeierstrassCurve
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.Selmer (Quad Cuts Γ ι)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical Topology nonZeroDivisors
namespace Stream
local notation "K₂" => ℂ_[2]
variable {α β δ:ℚ} {N p n j:ℕ} {M:Model} {z:ℍ} {χ:Quad ℚ}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

open Polynomial

theorem tag_test [NeZero N] (F:ComplexFrame α β) (hN:1<N)
    (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (h₀:N=n*2^j) (hn:Odd n) :
    ∃P:ℤ[X],P.map (Int.castRingHom (ZMod 2))≠0 ∧
      ∀ {V:Type} (s:Grid V) (F:V→(room N→+*K₂)) (τ:V→(ℂ→+*K₂)) (z:V→ℍ),
      OnPacket s F → CleanAt n P (F s.base) → ChartRow F τ z →
      (∀v,Landing.chart M N (z v) 1≠0) →
      (fun v=>τ v (scalar M N δ (z v)))∈s.row := by
  obtain ⟨x,y,W,hy,hxy,_,_,ht⟩:=F.start hN ha hb hab support hm hd hδ h
  obtain ⟨a,b,hb,_,hh⟩:=remove h₀ hn x y hy hxy
  obtain ⟨P,hP,H⟩:=unit_target h₀ hn hb
  refine ⟨P,hP,?_⟩
  intro V s F τ z hf hg hτ hw
  have h₁:=H _ (hf.bound s.base) hg
  have h₂ (v:V) : F v b≠0 := norm_ne_zero_iff.mp
    ((packet_unit s.small (hf.all b) s.base h₁ v).trans_ne one_ne_zero)
  have h₃ (v:V) : F v a=F v b*τ v (scalar M N δ (z v)) := by
    apply hh
    obtain ⟨hz,eq⟩:=hτ v
    rw [eq,RingHom.comp_apply,RingHom.comp_apply,ht _ hz (hw v),map_mul]
  have hr:=s.row.mul_mem (packet_inv s.small (hf.all b) s.base h₁) (hf.all a)
  convert hr using 1
  funext v
  change τ v _=(F v b)⁻¹*F v a
  rw [h₃,inv_mul_cancel_left₀ (h₂ v)]

theorem free_pair (F:ComplexFrame α β) (hN:1<N) (hd:δ≠0) (h:F.Match M N 0 δ) :
    ∃B:ℕ,∀p>B,p.Prime→ClearAt M N p ∧ ClearAt (fun _=>M 1) N p := by
  obtain ⟨b,hb⟩:=clean_at_all M hN (h.mono fun _ h=>h.1)
  obtain ⟨d,hD⟩:=clean_at_all (fun _=>M 1) hN (F.deflate_frame hd h).1
  exact ⟨max b d,fun p hp hu=>⟨hb p (by omega) hu,hD p (by omega) hu⟩⟩

def adjusted (M:Model) (α:ℚ) : Model :=
  fun i=>if i=2 then (α.num:MvPolynomial (Fin 2) ℤ)*M 2
    else (α.den:MvPolynomial (Fin 2) ℤ)*M i

theorem adjusted_value (M:Model) (α:ℚ) (N:ℕ) (z:ℍ) :
    Landing.chart (adjusted M α) N z 0=(α.den:ℂ)*Landing.chart M N z 0 ∧
    Landing.chart (adjusted M α) N z 2=(α.num:ℂ)*Landing.chart M N z 2 := by
  have h (v:Fin 2→ℂ) (x:ℤ) :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) v (x:MvPolynomial (Fin 2) ℤ)=(x:ℂ) :=
    map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) v) x
  simp [Landing.chart,Landing.coords,adjusted,h]

theorem adjusted_read (M:Model) (N:ℕ) (z:ℍ) (σ:ℂ→+*K₂) {x:K₂}
    (ha:α≠0) (hz:Landing.chart M N z 2≠0)
    (hx:σ (Landing.chart M N z 0)/σ (Landing.chart M N z 2)=(α:K₂)*x) (hn:x≠1) :
    Landing.chart (adjusted M α) N z 0≠Landing.chart (adjusted M α) N z 2 ∧
    (x-1)⁻¹ = σ (offset (adjusted M α) N z) := by
  have hv : σ (Landing.chart M N z 2)≠0 := (map_ne_zero_iff σ σ.injective).mpr hz
  let w := σ (Landing.chart (adjusted M α) N z 2)
  have he : (α.den:K₂)*(α:K₂)=(α.num:K₂) := by
    exact_mod_cast Rat.den_mul_eq_num α
  have hw : w≠0 := by
    unfold w
    rw [(adjusted_value M α N z).2,map_mul,map_intCast,←he]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast α.den_ne_zero)
      (Rat.cast_ne_zero.mpr ha)) hv
  have hh : σ (Landing.chart (adjusted M α) N z 0)=w*x := by
    unfold w
    rw [(adjusted_value M α N z).1,(adjusted_value M α N z).2,map_mul,map_natCast,
      map_mul,map_intCast,←he,(div_eq_iff hv).mp hx]
    ring
  constructor
  · intro he'
    rw [he'] at hh
    exact hn (mul_left_cancel₀ hw (hh.symm.trans (mul_one w).symm))
  rw [offset,map_div₀,map_sub,hh]
  change (x-1)⁻¹ = w / (w*x-w)
  rw [show w*x-w=w*(x-1) by ring,←div_div,div_self hw,one_div]

theorem acted (ht:Action σ ιc g τ) (w:ℤ_[2]ˣ) (P:Geom α β) :
    actualPlace (σ.comp ιc) α β (move α β (g w) P)=actualPlace ((τ w).comp ιc) α β P := by
  cases P with
  | zero => rfl
  | some x y h =>
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨(ht.2 w x).symm,(ht.2 w y).symm⟩

end Stream
end ReciprocalSums.CrossPrime.Triad
