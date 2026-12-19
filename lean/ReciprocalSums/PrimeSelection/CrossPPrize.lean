import ReciprocalSums.PrimeSelection.CrossPReal
import ReciprocalSums.PrimeSelection.CrossPDetect
import ReciprocalSums.PrimeSelection.CrossPUnram
import ReciprocalSums.PrimeSelection.CrossPHole
import ReciprocalSums.SimultaneousPrimes.CrossCompass

/-! The governing bit, the twist and its local exceptional place are
all fixed simultaneously.  In particular, later lifts cannot change
the companion prime. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 700000

def Vanish (a : Mark) (ℓ:ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (t:Γ ℚ) (g:Γ ℚ_[ℓ]), code a (atVertex ℓ t g)=0

theorem Positive.bound {a : Mark} (ha:Positive a) :
    ∃ R:ℕ, ∀ (ℓ:ℕ) [Fact ℓ.Prime], CleanTwist R ℓ → Vanish a ℓ := by
  obtain ⟨⟨x,hx,hξ⟩,⟨y,hy,hη⟩⟩ := ha
  refine ⟨x.num.natAbs+x.den+y.num.natAbs+y.den,?_⟩
  intro ℓ _ hc t g
  exact Prod.ext (zero_at hξ (v:=site ℓ) (hc.rat_square hx (by omega) (by omega)) t g)
    (zero_at hη (v:=site ℓ) (hc.rat_square hy (by omega) (by omega)) t g)

structure Prize (a c:Mark) (h:Γ ℚ→Scalar) (T ℓ:ℕ) [Fact ℓ.Prime] : Prop where
  law : Governs a c h
  active : CleanTwist T ℓ
  posa : Positive a
  posc : Positive c
  real : Normalized h
  va : Vanish a ℓ
  vc : Vanish c ℓ
  found : ∀t:Γ ℚ, ∃g:Γ ℚ_[ℓ], h (atVertex ℓ t g)=1
  inert : ∀g:Γ ℚ, AtInertia ℓ g → h g=0
  good : ∀q:ℕ, ∀[Fact q.Prime], IsSquare (-(ℓ:ℚ_[q])) ∨
    (T<q ∧ ∀g:Γ ℚ, AtInertia q g → h g=0 ∧ code a g=0 ∧ code c g=0)

theorem select_prime {a c:Mark} (ha:Positive a) (hc:Positive c) (hp:Crossed a c)
    (hz:∀v t, localZero (plane a c) v t) (T:ℕ) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (h:Γ ℚ→Scalar), Prize a c h T ℓ := by
  obtain ⟨h,hh⟩ := governs_at hz
  obtain ⟨f,hf,he⟩ := hh.normalize ha hc
  obtain ⟨r,hr⟩ := unramified_bound hf.lc
  obtain ⟨i,hi⟩ := unramified_bound (code_loc a)
  obtain ⟨j,hj⟩ := unramified_bound (code_loc c)
  obtain ⟨x,hx⟩ := ha.bound
  obtain ⟨y,hy⟩ := hc.bound
  let R := T+r+i+j+x+y
  obtain ⟨ℓ,hℓ,σ,hl,h7,hs,habs,ha₀,hc₀,h₀⟩ := hf.realize ha hc hp R
  have cl : CleanTwist R ℓ := ⟨hl,h7,hs⟩
  dsimp only [R] at hl cl
  refine ⟨ℓ,hℓ,f,hf,cl.mono (by omega),ha,hc,he,
    hx ℓ (cl.mono (by omega)),hy ℓ (cl.mono (by omega)),
    hf.detect habs ha₀ hc₀ h₀,?_,?_⟩
  · intro g hg
    exact (hr ℓ (by omega) g hg).trans hf.one
  intro q _
  by_cases hq : q≤R
  · exact Or.inl (hs q hq)
  dsimp only [R] at hq
  refine Or.inr ⟨by omega,?_⟩
  intro g hg
  exact ⟨(hr q (by omega) g hg).trans hf.one,
    (hi q (by omega) g hg).trans (code_one a),
    (hj q (by omega) g hg).trans (code_one c)⟩

end ReciprocalSums.CrossPrime.Govern
