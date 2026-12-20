import ReciprocalSums.DescentConditions.CrossDParcel
import ReciprocalSums.ModularForms.CrossHFace
import ReciprocalSums.SimultaneousPrimes.CrossRadicals

/-! One measured strip, signed CM companion and finite row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair.Pulse (Test centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Ray (positioned)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal IsLocalRing NumberField
open CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.QuadraticOrders
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

theorem sound_grade {k q h n d:ℕ} {α β:ℚ} {W:Type} [Field W] [NumberField W]
    [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {u:Oˣ} {B:Tape} {x:ClassGroup (𝓞 W)→O}
    {G:Geom α β→+K₂} {Y:CM.Disk (𝓞 W) (n+1)→Geom α β}
    (hb:Ray.Sound n d u x G Y B) {Z:Test h→K₂} {F:∀n,Test n→Test h→K₂} {R:Sheet O}
    (hs:SheetAt k q h Z (fun n θ η=>F n (inverseTest u θ) η) R)
    (hk:k≤n+1) (hq:n+1≤q) (ht:d+16<2^n)
    {z:ReciprocalSums.OnePlace.Dyadic} (h4:shave 3 z=Multiplicative.ofAdd 4)
    {l:ℤ} (he:(2:ℤ)∣l)
    (hY:∀{η:Test (n+1)} {ζ:AddChar (Tate.R (n+1)) K₂},
       η.IsPrimitive→ζ.IsPrimitive→F (n+1) η 0 =
          (2:K₂)^((n+1)+2)*(CM.AxisPair.Ray.factor l (η (red (n+1) (u.val*z.toAdd)))^2*Ray.paired η ζ x G Y)) :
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

variable {N p q r h:ℕ} [NeZero N] [Fact p.Prime]
    [Fact q.Prime] [Fact r.Prime] {α β δ:ℚ}
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ZMod (2^h)}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t d:ℕ} {b₀:Γ ℚ} {g₀:Γ k₂} {w:ℤ}

def Taken (α β δ:ℚ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂)
    (s t d:ℕ) (X:WithEis W p N q) (π₀:(𝓞 W)→+*ZMod N)
    (ιc:AA→+*ℂ) (J:Model) (R':Reps (𝓞 W) N r) (P:Split (𝓞 W) r)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h))
    (ψ:cutGroup χ→*Digit h) (u:Oˣ) (z:ClassGroup (𝓞 W)→O)
    (G:Geom α β→+K₂) (D:∀n,Fibre X.S.e X.o n) (c:ReciprocalSums.DescentCohomology.Ink.I h→O) (F:Sheet O) : Prop :=
  let V:=AxisPair.Integral.pile (AxisPair.Angle.address L a) (Angle.pay ιc J α β 1 X.o π₀ R' P)
  Parcel α β δ g₀ v Z h (branchMap hχ b₀ ψ) (branchAt α β b₀ ∘ V) c F ∧
    SheetAt s (s+t) h (centralProduct (bare0 X.o π₀ ιc J R' P L a G))
      (fun n ξ η=>mixedProduct (fun j=>bare X.o X.πN ιc J R' P L a z G (D j))
        n (inverseTest u ξ) η) F ∧
    edgeOrder (edge F)=↑(d+16:ℕ)

theorem take_sheet (sm:RadicalFrame α β) (M:Packet α β) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J w z b L a ψ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r x ψ)
    (hg:cyclo 2 g₀) {v:ℕ→Unram.L} {v':ℕ→ℕ→k₂}
    (hv:Compatible g₀ v) (he:ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.Corrects g₀ v v')
    {Z:Points (α:K₂) (β:K₂)→+K₂} (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ G)
    (H:FiniteSheet s (s+t) h (centralProduct (bare0 X.o π₀ ιc J R' P L a G))
      (mixedProduct (fun n=>bare X.o X.πN ιc J R' P L a z G (D n))))
    {n:ℕ} (hk : s ≤ n+1) (hq : n+1 ≤ s+t) (ht : d+16 < 2^n)
    {vp:cutGroup χ} (h4:shave 3 (θ vp)=Multiplicative.ofAdd 4)
    (heven:(2:ℤ)∣Series.pointTrace (E α β) r) (hb:(b vp).toAdd=u.val*(θ vp).toAdd)
    {B:Tape} (hB:Ray.Sound n d u z G (Triad.read ιc J α β ∘ (D (n+1)).genuine X.πN X.R) B)
    (hm:∀{ξ:Test (n+1)}{ζ:AddChar (Tate.R (n+1)) K₂},ξ.IsPrimitive→ζ.IsPrimitive→
      mixedProduct (fun e=>bare X.o X.πN ιc J R' P L a z G (D e)) (n+1) ξ 0 =
        (2:K₂)^((n+1)+2)*(CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (ξ (red (n+1) (b vp).toAdd))^2 *
          Ray.paired ξ ζ z G (Triad.read ιc J α β ∘ (D (n+1)).genuine X.πN X.R))) :
    ∃ (c:ReciprocalSums.DescentCohomology.Ink.I h→O) (F:Sheet O),Taken α β δ hχ b₀ g₀ v Z s t d X π₀ ιc J R' P L a ψ u z G D c F := by
  obtain ⟨F,c,hF,hc⟩:=Angle.Table.parcel M T hr hs hχ b₀ hg hv he hZ hd hG H u
  refine ⟨c,F,hc,hF,sound_grade hB hF hk hq ht h4 heven ?_⟩
  intro ξ ζ hξ hζ
  rw [←hb]
  exact hm hξ hζ

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
