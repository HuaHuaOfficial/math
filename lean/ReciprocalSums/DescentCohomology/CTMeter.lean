import ReciprocalSums.DescentCohomology.CTTally
import ReciprocalSums.DescentCohomology.CTRadius
import ReciprocalSums.Descent.SplitPrimes.Edge

/-!
# Two exact, integral one-height readings on the same companion

The polynomial for the old position is chosen before the character,
using the inverse of the actual unit in the angular coordinate.
The depleted trace at a split prime has its own integral representative.
This is not a simultaneous interpolation through several heights.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Quay QSeries.Wheel QSeries.Jet
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

local notation "K₂" => ℂ_[2]

variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m ε δ:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {L:PeriodPair} {α β:ℂ} {σ:ℂ→+*K₂}


variable {G:Geom m→+K₂} {b:ℕ→ℤ_[2]} {d:ℕ}
    {η θ:AddChar (ZMod (2^(n+1))) K₂} {ζ:AddChar (R (n+1)) K₂}
    {Y Z:Disk (𝓞 W) (n+1)→Geom m}

theorem SignedDisk.old {D:Fibre X.S.e X.o (n+1)}
    (hX:SignedDisk X M ιc σ δ G a D)
    (ho:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {v':cutGroup χ→ℤ_[2]} (law:∀g,Law ιc X.o X.S.e X.πN X.R a g (v' g))
    (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hG:Calibrated (σ.comp ιc) δ G)
    (hb:X.Marked b) (hk:2*charge (fun r=> -b r) (tame N).toList<2^n) :
    OldEdge (charge (fun r=> -b r) (tame N).toList) a G
      (read ιc M m ∘ D.genuine X.πN X.R) := by
  obtain ⟨hh,ht,⟨b',hb',τ,_,hτ,hr⟩,_⟩ := hX
  refine old_edge (b:=fun r=> -b r) (τ:=τ) X.S ho X.even hu hχ hs law hσ D ?_ ?_ hk M hG hh ?_
  · intro r hr
    obtain ⟨_,_,_,_,_,hne⟩ := hb r hr
    exact neg_ne_zero.mpr hne
  · intro r hr j
    rw [X.determined hb hb' hu r hr]
    exact hτ r hr j
  intro j
  have he := (hG _ (ht j).1).2
  have h := add_norm_le (hr j) (he.trans (by norm_num : (1:ℝ)/2≤2/3))
  rw [sub_add_sub_cancel] at h
  exact h

def reindexed (n:ℕ) (u:ℤ_[2]ˣ) (z:ZMod (2^(n+1))→ℤ_[2]) : PowerSeries ℤ_[2] :=
  ∑ i∈Finset.range (2^n), PowerSeries.C (z (i:ZMod (2^(n+1)))) *
    (1+PowerSeries.X)^(red (n+1) ((↑u⁻¹:ℤ_[2])*(i:ℤ_[2]))).val

def Positioned (π:RootRing ℤ_[2] n→+*K₂)
    (θ:AddChar (ZMod (2^(n+1))) K₂) : Prop :=
  Function.Injective π ∧ (∀ x:ℤ_[2],π (AdjoinRoot.of (shift ℤ_[2] n) x)=incl x) ∧
    π (character ℤ_[2] n)=θ 1

theorem positioned (hθ:θ.IsPrimitive) : ∃ π, Positioned π θ := by
  obtain ⟨π,hπ,hc,ht⟩ := chosen_dyadic hθ
  exact ⟨π,hπ,hc,ht⟩

variable {π:RootRing ℤ_[2] n→+*K₂}

theorem reindexed_eval (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    (hπ:Positioned π θ) (hd:Down 0 (n+1) u η θ) (z:ZMod (2^(n+1))→ℤ_[2]) :
    π (specialize h₂ n (reindexed n u z)) =
      ∑i∈Finset.range (2^n), η (i:ZMod (2^(n+1)))*incl (z (i:ZMod (2^(n+1)))) := by
  rw [reindexed,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he := hd ((↑u⁻¹:ℤ_[2])*(i:ℤ_[2]))
  rw [pow_zero,one_mul,←mul_assoc,Units.mul_inv,one_mul,map_natCast] at he
  have hx := specialize_polynomial h₂ n (Polynomial.C (z (i:ZMod (2^(n+1)))))
  rw [Polynomial.coe_C] at hx
  rw [map_mul,map_mul,map_pow,specialize_generator,map_pow,hπ.2.2,hx,
    ←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,←he,mul_comm]
  exact congrArg (fun x=>η (i:ZMod (2^(n+1)))*x) (hπ.2.1 _)

theorem common_radius (hη:η.IsPrimitive) (hθ:θ.IsPrimitive) :
    ‖η 1-1‖ = ‖θ 1-1‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by positivity:2^n≠(0:ℕ))).mp
    ((dyadic_radius hη).trans (dyadic_radius hθ).symm)

theorem reindexed_order (hπ:Positioned π θ)
    (hθ:θ.IsPrimitive) (hη:η.IsPrimitive) (hd:Down 0 (n+1) u η θ)
    (hj:j<2^n) (z:ZMod (2^(n+1))→ℤ_[2])
    (hz:edgeOrder (∑ i∈Finset.range (2^n),
      PowerSeries.C (z (i:ZMod (2^(n+1))))*(1+PowerSeries.X)^i)=↑j) :
    edgeOrder (reindexed n u z) = ↑j := by
  have hi : Irreducible (2:ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p:=2)
  have hb (x:ℤ_[2]) : ‖π (AdjoinRoot.of (shift ℤ_[2] n) x)‖ ≤ 1 := by
    rw [hπ.2.1,incl_norm]
    exact PadicInt.norm_le_one _
  rw [←norm_iff hi hb hπ.2.2 _ hj,reindexed_eval _ hπ hd,←common_radius hη hθ]
  refine Eq.trans ?_ ((half_norm_iff hη hj z).mpr hz)
  apply congrArg norm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_comm]; rfl

/-- The single-level trace with both horizontal neighbours deleted. -/
def afterSplit (n:ℕ) (t:ℤ) (w:ReciprocalSums.OnePlace.Dyadic)
    (B:PowerSeries ℤ_[2]) : PowerSeries ℤ_[2] :=
  ((t:PowerSeries ℤ_[2]) - (1+PowerSeries.X)^ReciprocalSums.DescentCohomology.Turn.exponent (n+1) w -
    (1+PowerSeries.X)^ReciprocalSums.DescentCohomology.Turn.exponent (n+1) w⁻¹)^2 * B

theorem afterSplit_eval (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    (hπ:Positioned π θ) (t:ℤ) (w:ReciprocalSums.OnePlace.Dyadic) (B:PowerSeries ℤ_[2]) :
    π (specialize h₂ n (afterSplit n t w B)) =
      Ray.factor t (θ (shave (n+1) w).toAdd)^2 * π (specialize h₂ n B) := by
  have hr : θ (shave (n+1) w⁻¹).toAdd = (θ (shave (n+1) w).toAdd)⁻¹ := by
    rw [map_inv,←AddChar.map_neg_eq_inv]; rfl
  simp only [afterSplit,Ray.factor,map_mul,map_pow,map_sub,map_intCast]
  have h₁ := ReciprocalSums.DescentCohomology.Seed.phase h₂ hπ.2.2.symm w
  have h₂' := (ReciprocalSums.DescentCohomology.Seed.phase h₂ hπ.2.2.symm w⁻¹).trans hr
  simp only [map_pow] at h₁ h₂'
  rw [h₁,h₂']

omit [Algebra.IsQuadraticExtension ℤ (𝓞 W)] in
theorem OldEdge.meter (h:OldEdge d a G Y)
    (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2]) (hj:2*d<2^n) (u:ℤ_[2]ˣ) :
    ∃ B:PowerSeries ℤ_[2],
    ∀ {θ η:AddChar (ZMod (2^(n+1))) K₂} {π:RootRing ℤ_[2] n→+*K₂}
      {ζ:AddChar (R (n+1)) K₂},
      θ.IsPrimitive → η.IsPrimitive → ζ.IsPrimitive → Down 0 (n+1) u η θ → Positioned π θ →
      edgeOrder B=↑(2*d) ∧ π (specialize h₂ n B)=Ray.paired η ζ a G Y := by
  obtain ⟨z,hz,hw⟩ := h
  refine ⟨reindexed n u z,?_⟩
  intro θ η π ζ hθ hη hζ hd hπ
  exact ⟨reindexed_order hπ hθ hη hd hj z hz,
    (reindexed_eval h₂ hπ hd z).trans (hw η ζ hη hζ).symm⟩

theorem Compare.meter [Fact r.Prime] {g:cutGroup χ}
    (hc:Compare (n+1) 0 u ψ r g a Y Z)
    (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2]) (hπ:Positioned π θ)
    (ht:j+16<2^n) (he:(2:ℤ)∣pointTrace m r)
    (h4:shave 3 (ψ g)=Multiplicative.ofAdd 4)
    (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) (hd:Down 0 (n+1) u η θ)
    {B:PowerSeries ℤ_[2]} (hb:edgeOrder B=↑j)
    (hY:π (specialize h₂ n B)=Ray.paired η ζ a G Y) :
    let B' := afterSplit n (pointTrace m r) (ψ g) B
    edgeOrder B'=↑(j+16:ℕ) ∧ π (specialize h₂ n B')=Ray.paired η ζ a G Z ∧
    ∀ W:PowerSeries ℤ_[2],π (specialize h₂ n W)=Ray.paired η ζ a G Z → edgeOrder W=↑(j+16:ℕ) := by
  intro B'
  have hZ : π (specialize h₂ n B')=Ray.paired η ζ a G Z := by
    rw [show B'=afterSplit n (pointTrace m r) (ψ g) B from rfl, afterSplit_eval h₂ hπ,
      hY,hc.paired (by omega) hη hζ hd G]
  have test (W:PowerSeries ℤ_[2]) (hw:π (specialize h₂ n W)=Ray.paired η ζ a G Z) :
      edgeOrder W=↑(j+16:ℕ) := by
    exact hc.paired_bit (B':=W) (U:=1) ht he h4 hη hζ hd G 1 h₂ hπ.1 hπ.2.2.symm hb isUnit_one
      (by rw [one_mul,hY]) (by rw [map_one,map_one,one_mul,one_mul,hw])
  exact ⟨test _ hZ,hZ,test⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
