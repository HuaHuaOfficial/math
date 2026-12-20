import ReciprocalSums.DescentCohomology.CTParcel
import ReciprocalSums.CMForms.CMPulseSigned

/-!
# A measured finite strip from the actual signed companion choice

Neither the tame ray nor the representatives are exchanged.
θ is rotated by the unique unit already used on the original disk.
The vertical branch-price at T=0 uses the unweighted input. The
Euler multiplier is read at η=0 on the same measured series.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

variable {N K p q r h:ℕ} [NeZero N] [Fact p.Prime]
    [Fact q.Prime] [Fact r.Prime] {m δ ε:ℚ}
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ZMod (2^h)}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t d:ℕ} {b₀:Γ ℚ} {g₀:Γ k₂} {w:ℤ}

def Taken (m δ:ℚ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (m:K₂)→+K₂)
    (s t d:ℕ) (X:WithEis W p N q) (π₀:(𝓞 W)→+*ZMod N)
    (ιc:AA→+*ℂ) (J:Model) (R':Reps (𝓞 W) N r) (P:Split (𝓞 W) r)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h))
    (ψ:cutGroup χ→*Digit h) (u:Oˣ) (z:ClassGroup (𝓞 W)→O)
    (G:Geom m→+K₂) (D:∀n,Fibre X.S.e X.o n) (c:I h→O) (F:Sheet O) : Prop :=
  let V:=Integral.pile (Angle.address L a) (Angle.pay ιc J m 1 X.o π₀ R' P)
  Parcel m δ g₀ v Z h (branchMap hχ b₀ ψ) (branchAt m b₀ ∘ V) c F ∧
    SheetAt s (s+t) h (centralProduct (bare0 X.o π₀ ιc J R' P L a G))
      (fun n ξ η=>mixedProduct (fun j=>bare X.o X.πN ιc J R' P L a z G (D j))
        n (inverseTest u ξ) η) F ∧
    edgeOrder (edge F)=↑(d+16:ℕ)

theorem take_sheet (sm:Sample K ε m) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J w z b L a ψ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r x ψ)
    (hg:cyclo 2 g₀) {v:ℕ→Unram.L} {v':ℕ→ℕ→k₂}
    (hv:Compatible g₀ v) (he:Corrects g₀ v v')
    {Z:Points (m:K₂)→+K₂} (hZ:NormalLog (m:=m) Z)
    (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ G)
    (H:FiniteSheet s (s+t) h (centralProduct (bare0 X.o π₀ ιc J R' P L a G))
      (mixedProduct (fun n=>bare X.o X.πN ιc J R' P L a z G (D n))))
    {n:ℕ} (hk : s ≤ n+1) (hq : n+1 ≤ s+t) (ht : d+16 < 2^n)
    {vp:cutGroup χ} (h4:shave 3 (θ vp)=Multiplicative.ofAdd 4)
    (heven:(2:ℤ)∣pointTrace m r) (hb:(b vp).toAdd=u.val*(θ vp).toAdd)
    {B:Tape} (hB:Ray.Sound n d u z G (read ιc J m ∘ (D (n+1)).genuine X.πN X.R) B)
    (hm:∀{ξ:Test (n+1)}{ζ:AddChar (Tate.R (n+1)) K₂},ξ.IsPrimitive→ζ.IsPrimitive→
      mixedProduct (fun e=>bare X.o X.πN ιc J R' P L a z G (D e)) (n+1) ξ 0 =
        (2:K₂)^((n+1)+2)*(Ray.factor (pointTrace m r) (ξ (red (n+1) (b vp).toAdd))^2 *
          Ray.paired ξ ζ z G (read ιc J m ∘ (D (n+1)).genuine X.πN X.R))) :
    ∃ (c:I h→O) (F:Sheet O),Taken m δ hχ b₀ g₀ v Z s t d X π₀ ιc J R' P L a ψ u z G D c F := by
  obtain ⟨F,c,hF,hc⟩:=Angle.Table.parcel sm T hr hs hχ b₀ hg hv he hZ hd hG H u
  refine ⟨c,F,hc,hF,sound_grade hB hF hk hq ht h4 heven ?_⟩
  intro ξ ζ hξ hζ
  rw [←hb]
  exact hm hξ hζ

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
