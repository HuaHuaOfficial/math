import ReciprocalSums.ModularForms.CrossHMoored
import ReciprocalSums.ModularForms.CrossHEdge
import ReciprocalSums.DescentCohomology.CTMeter

/-! Exact measurement on a single global CM row, at both conductors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair CM.Return CM.QSeries.Jet Filter
open CM.AxisPair.Ray (Siblings Down Positioned positioned reindexed reindexed_order reindexed_eval afterSplit afterSplit_eval)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
namespace Ray
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {α β δ:ℚ} {M:Model}
    {D₀:ComplexFrame α β} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {σ:ℂ→+*K₂}
variable {G:Geom α β→+K₂} {b:ℕ→ℤ_[2]} {d:ℕ}
    {η θ:AddChar (ZMod (2^(n+1))) K₂} {ζ:AddChar (R (n+1)) K₂}
    {Y Z:CM.Disk (𝓞 W) (n+1)→Geom α β}

theorem SignedDisk.old {D:Fibre X.S.e X.o (n+1)}
    (hX:SignedDisk X M ιc σ δ G a D)
    (ho:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {v':cutGroup χ→ℤ_[2]} (law:∀g,Law ιc X.o X.S.e X.πN X.R a g (v' g))
    (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hG:Calibrated (σ.comp ιc) δ G)
    (hb:X.Marked b) (hk:2*charge (fun r=> -b r) (tame N).toList<2^n) :
    OldEdge (charge (fun r=> -b r) (tame N).toList) a G
      (Triad.read ιc M α β ∘ D.genuine X.πN X.R) := by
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

theorem OldEdge.meter (h:OldEdge d a G Y)
    (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2]) (hj:2*d<2^n) (u:ℤ_[2]ˣ) :
    ∃ B:PowerSeries ℤ_[2],
    ∀ {θ η:AddChar (ZMod (2^(n+1))) K₂} {π:RootRing ℤ_[2] n→+*K₂}
      {ζ:AddChar (R (n+1)) K₂},
      θ.IsPrimitive → η.IsPrimitive → ζ.IsPrimitive → Down 0 (n+1) u η θ → Positioned π θ →
      edgeOrder B=↑(2*d) ∧ π (specialize h₂ n B)=Triad.Ray.paired η ζ a G Y := by
  obtain ⟨z,hz,hw⟩ := h
  refine ⟨reindexed n u z,?_⟩
  intro θ η π ζ hθ hη hζ hd hπ
  exact ⟨reindexed_order hπ hθ hη hd hj z hz,
    (reindexed_eval h₂ hπ hd z).trans (hw η ζ hη hζ).symm⟩

theorem Compare.meter [Fact r.Prime] {π:RootRing ℤ_[2] n→+*K₂} {g:cutGroup χ}
    (hc:Compare (n+1) 0 u ψ r g a Y Z)
    (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2]) (hπ:Positioned π θ)
    (ht:j+16<2^n) (he:(2:ℤ)∣Series.pointTrace (E α β) r)
    (h4:shave 3 (ψ g)=Multiplicative.ofAdd 4)
    (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) (hd:Down 0 (n+1) u η θ)
    {B:PowerSeries ℤ_[2]} (hb:edgeOrder B=↑j)
    (hY:π (specialize h₂ n B)=Triad.Ray.paired η ζ a G Y) :
    let B' := afterSplit n (Series.pointTrace (E α β) r) (ψ g) B
    edgeOrder B'=↑(j+16:ℕ) ∧ π (specialize h₂ n B')=Triad.Ray.paired η ζ a G Z ∧
    ∀ W:PowerSeries ℤ_[2],π (specialize h₂ n W)=Triad.Ray.paired η ζ a G Z → edgeOrder W=↑(j+16:ℕ) := by
  intro B'
  have hZ : π (specialize h₂ n B')=Triad.Ray.paired η ζ a G Z := by
    rw [show B'=afterSplit n (Series.pointTrace (E α β) r) (ψ g) B from rfl, afterSplit_eval h₂ hπ,
      hY,hc.paired (by omega) hη hζ hd G]
  have test (W:PowerSeries ℤ_[2]) (hw:π (specialize h₂ n W)=Triad.Ray.paired η ζ a G Z) :
      edgeOrder W=↑(j+16:ℕ) := by
    exact hc.paired_bit (B':=W) (U:=1) ht he h4 hη hζ hd G 1 h₂ hπ.1 hπ.2.2.symm hb isUnit_one
      (by rw [one_mul,hY]) (by rw [map_one,map_one,one_mul,one_mul,hw])
  exact ⟨test _ hZ,hZ,test⟩

end Ray
end ReciprocalSums.CrossPrime.Triad
