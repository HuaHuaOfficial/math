import ReciprocalSums.PrimeSelection.CrossPCollect
import ReciprocalSums.GaloisActions.CrossGBase

/-! One real signed sheet and one cut throughout: finite order of the actual
old trace is retained, the Kummer test is identically zero. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


def Port {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {α β:ℚ} {χ:Quad ℚ} (sm:RadicalFrame α β) (_V:Axes (Geom α β)) (δ:ℚ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ→ℕ) (γ:ℕ→cutGroup χ) (d:ℕ)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ) : Prop :=
  ∃ (_:∀i,Fact (r i).Prime) (π₀:(𝓞 W)→+*ZMod N), Reverse X.o X.πN π₀ ∧
  ∃ (σ:ℂ→+*K₂) (G:Geom α β→+K₂), (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧
  ∃ (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Ray.Mounted θ d X J ιc z G u D ∧
  ∃ (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂),
    emb b₀=σ.comp ιc ∧ cyclo 2 g₀ ∧ Compatible g₀ v ∧ NormalLog (α:=α) (β:=β) Z ∧
    let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
    ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ),
        IsOfFinAddOrder (oldTrace π₀ X.o X.R (Triad.read ιc J α β)) ∧
        ∀ᶠ n:ℕ in atTop, ∀ j t:ℕ, admissible N (n+1+2)→∀ᶠ i in atTop,
        Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=X.R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At (sm.pos.trans sm.lt).ne' sm.pos.ne' X.o π₀ ιc R' P sm.lt.ne' J 1 j L a ψ 0 ∧
            centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 = 0 ∧
            ∃ (c:ReciprocalSums.DescentCohomology.Ink.I h→O) (F:Sheet O), Taken α β δ hs b₀ g₀ v Z (n+1) t d X π₀ ιc J R' P L a ψ u z G D c F

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
