import ReciprocalSums.PrimeSelection.CrossPFrob
import ReciprocalSums.SimultaneousPrimes.CrossSingleCup
import ReciprocalSums.Descent.LocalSpin

/-! Normalize the central bit at infinity. Every conjugate has the
same value on the zero fiber; this does not select a special real embedding. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {a c : Mark} {h : G → Scalar}

theorem zero_at {x : ℚ} {χ : Quad ℚ} (hχ : Cuts x χ)
    {v : Site} (hx : IsSquare (placeMap v x)) (t : G) (g : Γ (atSite v)) :
    bits χ (twistedRes v t g)=0 := by
  have he : ReciprocalSums.Selmer.restrict (placeMap v) χ = 1 :=
    ((hχ.restrict _).eq_iff cuts_one).mpr (by rwa [div_one])
  rw [twist_bit,he]
  simp [bits]

theorem Positive.real_zero (ha : Positive a) (t : G) (g : Γ (atSite none)) :
    code a (twistedRes none t g)=0 := by
  have hu (χ : Quad ℚ) (hx : ∃ x : ℚ, 0<x ∧ Cuts x χ) :
      bits χ (twistedRes none t g)=0 := by
    obtain ⟨x,hl,he⟩ := hx
    refine zero_at he (v:=none) ?_ t g
    change IsSquare (x:ℝ)
    have h' : 0 ≤ (x:ℝ) := by exact_mod_cast hl.le
    exact ⟨Real.sqrt x,by simpa [sq] using (Real.sq_sqrt h').symm⟩
  exact Prod.ext (hu _ ha.1) (hu _ ha.2)

def Normalized (h : G → Scalar) := ∀ (t:G) (g:Γ (atSite none)), h (twistedRes none t g)=0

theorem Governs.normalize (hh : Governs a c h) (ha : Positive a) (hc : Positive c) :
    ∃ f, Governs a c f ∧ Normalized f := by
  obtain ⟨χ,hχ⟩ := cuts_exists (by norm_num : (-1:ℚ)≠0)
  obtain ⟨y,hy,he⟩ := (Nat.card_eq_two_iff' (1:Γ (atSite none))).mp Compass.real_order
  let z := twistedRes none 1 y
  have hz : bits χ z=1 := by
    have hu : χ z≠1 := by
      intro h₀
      have hi : y∈decomp (Center.cutGroup χ) none 1 := h₀
      rw [Compass.real_bot (by norm_num : (-1:ℚ)<0) hχ,Subgroup.mem_bot] at hi
      exact hy hi
    simp [bits,hu]
  let f : G→Scalar := fun u => h u+h z*bits χ u
  have hf : Governs a c f := by
    constructor
    · intro g
      filter_upwards [hh.lc g,(bits_char χ).1 g] with j e e'
      simp only [f,e,e']
    intro g j
    dsimp only [f]
    rw [(bits_char χ).2 _ (by simp) _ (by simp)]
    linear_combination hh.law g j
  refine ⟨f,hf,?_⟩
  intro t g
  have hzero : f (twistedRes none 1 g)=0 := by
    by_cases hg : g=1
    · rw [hg,map_one,hf.one]
    rw [he g hg]
    change h z+h z*bits χ z=0
    rw [hz,mul_one,twice]
  have e : twistedRes none t g=t*twistedRes none 1 g*t⁻¹ := by
    change t*resGal (placeMap none) g*t⁻¹=t*(1*resGal (placeMap none) g*(1:G)⁻¹)*t⁻¹
    simp
  rw [e,hf.conj (ha.real_zero 1 g) (hc.real_zero 1 g),hzero]

end ReciprocalSums.CrossPrime.Govern
