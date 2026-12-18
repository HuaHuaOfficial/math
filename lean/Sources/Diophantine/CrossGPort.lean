import DotsCrossPCollect
import DotsCrossGBase

/-! One real signed sheet and one cut throughout: finite order of the actual
old trace is retained, the Kummer test is identically zero. -/
set_option autoImplicit false
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open AstraSelmer (Quad Γ Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open G5.AstraTate (Axes)
open DotsCurve.Derivative
open scoped Classical nonZeroDivisors DotsCurve.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet G5.AstraOnePlace
open AstraQuadraticOrder NumberField
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Ink DotsCurve.Horizontal
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


def Port {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {α β:ℚ} {χ:Quad ℚ} (sm:RadicalFrame α β) (_V:Axes (Geom α β)) (δ:ℚ)
    (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic) (r:ℕ→ℕ) (γ:ℕ→cutGroup χ) (d:ℕ)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ) : Prop :=
  ∃ (_:∀i,Fact (r i).Prime) (π₀:(𝓞 W)→+*ZMod N), Reverse X.o X.πN π₀ ∧
  ∃ (σ:ℂ→+*K₂) (G:Geom α β→+K₂), (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧
  ∃ (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Ray.Mounted θ d X J ιc z G u D ∧
  ∃ (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂),
    emb b₀=σ.comp ιc ∧ cyclo 2 g₀ ∧ Compatible g₀ v ∧ NormalLog (α:=α) (β:=β) Z ∧
    let b:=(G5.AstraOnePlace.scale u.val).comp θ
    ∃(hs:DotsCT.LocalTwo.Splits χ),
        IsOfFinAddOrder (oldTrace π₀ X.o X.R (Triad.read ιc J α β)) ∧
        ∀ᶠ n:ℕ in atTop, ∀ j t:ℕ, admissible N (n+1+2)→∀ᶠ i in atTop,
        Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=X.R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (AstraRay.relations (cutGroup χ) (r i)) x → AstraRay.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At (sm.pos.trans sm.lt).ne' sm.pos.ne' X.o π₀ ιc R' P sm.lt.ne' J 1 j L a ψ 0 ∧
            centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 = 0 ∧
            ∃ (c:DotsCT.Ink.I h→O) (F:Sheet O), Taken α β δ hs b₀ g₀ v Z (n+1) t d X π₀ ιc J R' P L a ψ u z G D c F

end Pulse
end DotsLift.CrossPrime.Triad
end

#print axioms DotsLift.CrossPrime.Triad.Pulse.Port
