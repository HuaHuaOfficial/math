import ReciprocalSums.DescentCohomology.CTHarbour
import ReciprocalSums.DescentCohomology.CTAttach

/-! One-sided edge detection suffices, even if the determinant could vanish
on the arithmetic edge a priori.  Price recovers the reverse bound.
No coefficient at the first permissible exponent is postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Station
open PowerSeries Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Horizontal PowerSeries.WithPiTopology
open scoped Classical PowerSeries.WithPiTopology Topology

theorem carry_low {J ι:Type} [Fintype J] [DecidableEq J]
    {V:Ultrafilter ι} {M:ι→Board J} {B:Board J} {d:ℕ}
    (h₂:(2:ℤ_[2])∈maximalIdeal ℤ_[2])
    (h:Tendsto M V (𝓝 B))
    (hd:∀ᶠ i in V, X^d ∣ Glue.under (Glue.edge (M i).det)) :
    ↑d ≤ edgeOrder (edge B.det) := by
  have ht:Tendsto (fun i=>(M i).det) V (𝓝 B.det):=(continuous_id.matrix_det.tendsto B).comp h
  apply PowerSeries.nat_le_order_iff.mpr
  intro n hn
  have hk:=keep (edge_limit ht) n 0 (hd.mono fun i hi=>X_pow_dvd_iff.mp hi n hn)
  rw [Glue.under,coeff_map] at hk
  rw [coeff_map]
  exact (moved h₂ (RingHom.id ℤ_[2]) _).mpr hk

end ReciprocalSums.DescentCohomology.Station
end

noncomputable section
namespace ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator PowerSeries IsLocalRing
open scoped Classical
local notation "O" => ℤ_[2]
local notation "R" => Sheet O

variable {L W:R} {d:ℕ}

theorem priced_edge (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (constantCoeff L)≠0)
    (hw:edgeOrder (edge W)=↑d) (ht:ReflectedTests h₂ L W) :
    edgeOrder (edge L)≤↑d := by
  have hB:HighTests (L*skew L) (W^2):=by
    intro N
    obtain ⟨n,hn,p,hp,hq⟩:=ht N
    exact ⟨n,hn,reflect_product h₂ hp hq⟩
  obtain ⟨q,hq⟩:=integral_division h₂ (reflected_center hl) hB
  have h:=congrArg (fun z:R=>edgeOrder (edge z)) hq
  change edgeOrder (edge (W^2))=edgeOrder (edge (L*skew L*q)) at h
  rw [sq,map_mul,map_mul,map_mul,edge_order_mul,edge_order_mul,edge_order_mul,
    skew_edge,turn_order,hw] at h
  generalize edgeOrder (edge L)=a at h ⊢
  generalize edgeOrder (edge q)=b at h
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;>
    simp [←Nat.cast_add] at * <;> omega

theorem priced_order (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (constantCoeff L)≠0)
    (he:↑d≤edgeOrder (edge L)) (hw:edgeOrder (edge W)=↑d) (ht:ReflectedTests h₂ L W) :
    order (up (constantCoeff L))=order (up (constantCoeff W)) :=
  reflected_order h₂ hl (le_antisymm (priced_edge h₂ hl hw ht) he) hw.le ht

end ReciprocalSums.DescentCohomology.Ink
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}

theorem close_lower {L:Sheet O}
    (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff L)≠0)
    (he:↑(d+16:ℕ)≤edgeOrder (edge L)) (hw:edgeOrder (edge F)=↑(d+16:ℕ))
    (hr:∀n≥s₀,∃P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))
    (hp:∀ᶠ n in atTop,∀P:I (n+1)→Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P→
        sampleAt h₂ n F≠0 → Price h₂ n L (ReciprocalSums.DescentCohomology.Ink.stamp P))
    {j:Tape} (hF:PowerSeries.order (up (PowerSeries.constantCoeff F))=(2:ℕ) • PowerSeries.order (up j)) :
    PowerSeries.order (up (PowerSeries.constantCoeff L))=(2:ℕ) • PowerSeries.order (up j) := by
  refine (priced_order h₂ hl he hw ?_).trans hF
  intro N
  obtain ⟨n,hn,hs',h⟩:=((eventually_ge_atTop N).and ((eventually_ge_atTop s₀).and hp)).exists
  obtain ⟨P,hP,ha⟩:=hr n hs'
  by_cases hx:sampleAt h₂ n F=0
  · have h0:sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (0:I (n+1)→Tape))=0:=by
      simp [ReciprocalSums.DescentCohomology.Ink.stamp,sampleAt]
    refine ⟨n,hn,0,primitive_price h₂ ?_,?_⟩
    · rw [h0,zero_pow (by decide : (2:ℕ)≠0)]
      exact dvd_zero _
    · rw [hx,h0,zero_mul]
  exact ⟨n,hn,P,h P hP hx,ha⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
