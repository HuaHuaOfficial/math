import ReciprocalSums.DescentCohomology.CTJoint
import ReciprocalSums.DescentCohomology.CTRotate
import ReciprocalSums.DescentCohomology.CTReflect
import ReciprocalSums.DescentCohomology.CTStation

/-!
Residue-order collars on the same arithmetic edge.  Only
the individual coefficient being tested needs to stabilize.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.DescentCohomology.Ink
open PowerSeries ReciprocalSums.EllipticCurves.Horizontal Filter PowerSeries.WithPiTopology IsLocalRing
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]
variable {ι:Type} {V:Filter ι} [V.NeBot]

omit [V.NeBot] in
theorem stable_digit {f:ι→Tape} {F:Tape} (hf:Tendsto f V (𝓝 F)) (n:ℕ) :
    ∀ᶠ i in V, coeff n (PowerSeries.map (residue O) (f i))=
      coeff n (PowerSeries.map (residue O) F) := by
  have h:=((continuous_coeff O n).tendsto F).comp hf
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))] with i hi
  change dist (coeff n (f i)) (coeff n F)<1 at hi
  rw [dist_eq_norm,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
    ←residue_eq_zero_iff,map_sub,sub_eq_zero] at hi
  rw [coeff_map,coeff_map]
  exact hi

theorem stable_grade {f:ι→Sheet O} {F:Sheet O}
    (hf:Tendsto f V (𝓝 F)) {d:ℕ} (he:∀ᶠ i in V,edgeOrder (edge (f i))=d) :
    edgeOrder (edge F)=d := by
  have ht:Tendsto (fun i=>edge (f i)) V (𝓝 (edge F)) := ReciprocalSums.DescentCohomology.Station.edge_limit hf
  unfold edgeOrder at he ⊢
  apply order_eq_nat.mpr
  constructor
  · obtain ⟨i,hi,hi'⟩:=(he.and (stable_digit ht d)).exists
    rw [←hi']
    exact (order_eq_nat.mp hi).1
  · intro n hn
    obtain ⟨i,hi,hi'⟩:=(he.and (stable_digit ht n)).exists
    rw [←hi']
    exact (order_eq_nat.mp hi).2 n hn


open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open AxisPair.Ray AxisPair.Pulse ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer
local notation "K₂" => ℂ_[2]

theorem sound_grade {k q h n d:ℕ} {m:ℚ} {W:Type} [Field W] [NumberField W]
    [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {u:Oˣ} {B:Tape} {x:ClassGroup (𝓞 W)→O}
    {G:Geom m→+K₂} {Y:Disk (𝓞 W) (n+1)→Geom m}
    (hb:Sound n d u x G Y B) {Z:Test h→K₂} {F:∀n,Test n→Test h→K₂} {R:Sheet O}
    (hs:SheetAt k q h Z (fun n θ η=>F n (inverseTest u θ) η) R)
    (hk:k≤n+1) (hq:n+1≤q) (ht:d+16<2^n)
    {z:ReciprocalSums.OnePlace.Dyadic} (h4:shave 3 z=Multiplicative.ofAdd 4)
    {l:ℤ} (he:(2:ℤ)∣l)
    (hY:∀{η:Test (n+1)} {ζ:AddChar (Tate.R (n+1)) K₂},
       η.IsPrimitive→ζ.IsPrimitive→F (n+1) η 0 =
          (2:K₂)^((n+1)+2)*(factor l (η (red (n+1) (u.val*z.toAdd)))^2*paired η ζ x G Y)) :
    edgeOrder (edge R)=↑(d+16:ℕ) := by
  obtain ⟨e,he₀⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1))
  obtain ⟨θ,hθ⟩ : ∃θ:Test (n+1),θ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ he₀⟩
  obtain ⟨e',he₁⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1+2))
  obtain ⟨ζ,hζ⟩ : ∃ζ:Test (n+1+2),ζ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ he₁⟩
  obtain ⟨π,hπ⟩:=positioned hθ
  have hp:=primitive_test u hθ
  refine rotated_bit u hs hk hq ht h4 he hθ hπ hb.1 ?_
  rw [hb.2 hθ hp hζ (inverse_test u θ) hπ]
  exact hY hp hζ

end ReciprocalSums.DescentCohomology.Ink
end
/-!
# One ordinary row and one paired 2-variable series at the same height
The clock and the coefficients come from exactly the same table,
using the reversed marking only for the T=0 row.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]

structure Parcel (m δ:ℚ) (g:G) (v:ℕ→L) (Z:Points (m:C)→+C)
    (h:ℕ) (t:G→*Multiplicative (I h)) (Y:I h→Geom (m:k))
    (c:I h→O) (W:Sheet O) : Prop where
  constant : IsLocallyConstant t
  tame : ∀σ∈inertia,t σ=1
  shift : Shift t Y
  bound : ∀i,‖c i‖≤1/2
  bill : Billed (m:=m) g (v h) h t Z Y (fun i=>(c i:k))
  paired : ∃A B wave:I h→O, PowerSeries.constantCoeff W=stamp wave ∧
      FinitePair (δ.den:O) (δ.num:O) A B c wave

theorem branch_lc {χ:Quad ℚ} {h:ℕ} (hχ:Splits χ) (b₀:GI)
    (ρ:cutGroup χ→*ReciprocalSums.OnePlace.Digit h) (hρ:Continuous ρ) :
    IsLocallyConstant (branchMap hχ b₀ ρ) := by
  have ht : Continuous (fun σ:G=>send b₀ σ) :=
    (continuous_const.mul (resGal (Rat.castHom k)).continuous).mul continuous_const
  have hc:Continuous (fun σ:G=>(⟨_,cut_send hχ b₀ σ⟩:cutGroup χ)) :=
    ht.subtype_mk _
  exact fun s=>(hρ.comp hc).isOpen_preimage s (isOpen_discrete _)

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open Velu Return Return.Landing QSeries ReciprocalSums.OnePlace
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System

local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {m:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {lg₀:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {hm:m≠0} {hl:m≠1} {e:A→+*ℤ_[2]}


open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]

variable {K:ℕ} {ε δ:ℚ} {logG:Geom m→+C}

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
  [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.parcel (s:Sample K ε m)
    (T:Table o π π₀ ιc e R P hm hl M w z b lg₀ a ρ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ρ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) {g:G} (hg:cyclo 2 g)
    {v:ℕ→Unram.L} {u:ℕ→ℕ→ℚ_[2]} (hv:Compatible g v) (he:Corrects g v u)
    {Z:Points (m:C)→+C} (hZ:NormalLog (m:=m) Z)
    (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ logG)
    {k q:ℕ} {Y:∀n,Pulse.Test n→Pulse.Test h→C}
    (raw:Pulse.FiniteSheet k q h (Pulse.centralProduct (Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y)
    (α:Oˣ) :
    let V:=Integral.pile (address lg₀ a) (pay ιc M m 1 o π₀ R P)
    ∃(W:Sheet O) (c:I h→O),
      SheetAt k q h (Pulse.centralProduct (Pulse.bare0 o π₀ ιc M R P lg₀ a logG))
        (fun n θ η=>Y n (inverseTest α θ) η) W ∧
      Parcel m δ g v Z h (branchMap hχ b₀ ρ) (branchAt m b₀ ∘ V) c W := by
  intro V
  obtain ⟨W,hW,c,wave,hn,hb,hx,hf⟩:=Table.joint s T hr hs hχ b₀ hg hv he hZ hd hG
    (rotated_sheet α raw)
  have hc:∀σ:cutGroup χ,∀i,act m σ.val (V i)=V (i+(ρ σ).toAdd) :=
    Integral.pile_equivariant (ordinary m) ρ (address lg₀ a) (pay ιc M m 1 o π₀ R P) T.bare_translated
  refine ⟨W,c,hW,branch_lc hχ b₀ ρ hs.1,?_,?_,hn,hb,_,_,wave,hx,hf⟩
  · intro σ hσ
    exact inertia_quiet hr hs ⟨_,cut_send hχ b₀ σ⟩ (local_inertia b₀ hσ)
  · intro σ i
    exact (branch_move b₀ σ (V i)).symm.trans
      (congrArg (branchAt m b₀) (hc ⟨_,cut_send hχ b₀ σ⟩ i))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
end
