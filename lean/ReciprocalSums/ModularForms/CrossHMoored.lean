import ReciprocalSums.ModularForms.CrossHSigned

/-! The common real CM disk with its actual primitive directions and
actual finite signed estimates, at exponent zero. -/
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
open CM.AxisPair.Ray (cross same_fibre Siblings Down exponent_zero)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
namespace Ray
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {α β δ:ℚ} {M:Model}
    {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {σ:ℂ→+*K₂}

def Moored (χ:Quad ℚ) (α β δ:ℚ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ)
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ)
    (D₀:ComplexFrame α β) (c:ℂ) : Prop :=
  ∃ σ:ℂ→+*K₂, (∀ x, σ (X.o.i x)=incl (X.S.e x)) ∧
  ∃ G:Geom α β→+K₂, Calibrated (σ.comp ιc) δ G ∧
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^0*(u.val*(ψ g).toAdd))) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+1),
        let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
        SignedDisk X M ιc σ δ G a D ∧
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) 0 u ψ a X ιc M D₀ c D ∧
        ∀ (θ:AddChar (ZMod (2^(n+1))) K₂), θ.IsPrimitive →
        ∃ η:AddChar (ZMod (2^(n+1))) K₂, η.IsPrimitive ∧ Down 0 (n+1) u η θ ∧
          sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0 ∧
          ∀ (O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
            [IsAdicComplete (maximalIdeal O) O] (hi:Irreducible (2:O))
            (κ:O→+*K₂), Function.Injective κ →
          ∃ π:RootRing O n→+*K₂, Function.Injective π ∧
            (∀x:O, π (AdjoinRoot.of (shift O n) x)=κ x) ∧ π (character O n)=θ 1 ∧
          ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
            (P:Split (𝓞 W) (l i))
            (H:Siblings D X.R a P ((2:ℤ_[2])^0*(u.val*(ψ (v i)).toAdd))),
            let Z := trace H Y
            Compare (n+1) 0 u ψ (l i) (v i) a Y Z ∧
            ∀ (ζ:AddChar (R (n+1)) K₂) (t:K₂) (B B' U:PowerSeries O) (j:ℕ),
              ζ.IsPrimitive → j+16<2^n → edgeOrder B=j → IsUnit U →
              π (specialize (two_mem hi) n B)=t * paired η ζ a G Y →
              π (specialize (two_mem hi) n B')=
                π (specialize (two_mem hi) n U) * t * paired η ζ a G Z →
              edgeOrder B'=↑(j+16:ℕ)

theorem moored (F:ComplexFrame α β) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (hp:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (hc:(tame N).toList.prod^2 ∣ N)
    (hM:F.Param M hN 0 c) (hX:Realized χ α β M X ιc)
    (hg:Gauged χ α β p ψ l v) : Moored χ α β δ ψ l v X M ιc F c := by
  obtain ⟨σ,hσ⟩ := Tate.place X.S X.o
  have hδ' : ‖(δ:K₂)‖≤1 := by
    have hv : ‖algebraMap ℚ_[2] K₂ (δ:ℚ_[2])‖ = ‖(δ:ℚ_[2])‖ :=
      PadicComplex.norm_extends' 2 (δ:ℚ_[2])
    rw [map_ratCast] at hv
    exact hv.trans_le hδ
  obtain ⟨G,hG,hall⟩ := hg (σ.comp ιc) δ hd hδ'
  obtain ⟨a,ha,d,u,law,k₀,hdata⟩ := hall N q W X M ιc hN F c hu hM
    (Filter.Eventually.mono h fun _ h => h.1) hX
  have hd₀ := exponent_zero X.S hp X.even hu hχ hs
    (v:=fun g=>u.val*(ψ g).toAdd) (d:=d) law
  subst d
  obtain ⟨k₁,hread⟩ := signed_disk (X:=X) F hα hβ hab hp hχ hs hu hN support hm hd hδ h hσ hc ha
    (b':=fun g => (2:ℤ_[2])^0*(u.val*(ψ g).toAdd)) law hG
  refine ⟨σ,hσ,G,hG,a,ha,u,law,max k₀ k₁,?_⟩
  intro n hn
  obtain ⟨D,hdisk⟩ := hdata n (by omega)
  exact ⟨D,hread n (by omega) D,hdisk⟩

end Ray
end ReciprocalSums.CrossPrime.Triad
