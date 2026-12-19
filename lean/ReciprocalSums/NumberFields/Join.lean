import ReciprocalSums.NumberFields.Budget
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

/-- Precisely the fixed number-field prime ideal input. The old modulus and
the archimedean shape do not move with the desired saving. V is the same
for ALL powers, in particular for the empty product. -/
def Uniform (K N : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (c : Ideal (𝓞 E))
    (t η : ℚ) (m : ℕ) (V : ℝ) : Prop :=
  ∀ j n : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ T : Finset ℕ, ∀ hp : ∀ p ∈ T, p.Prime,
      Large N (index T hp) →
      ((∏ p ∈ T, p:ℕ):ℝ) ≤ Real.log X ^ j →
      Single K e β c t η ((X:ℝ)/dilation K η e β) (V*(X:ℝ)^2)
        ((X:ℝ)^2 / Real.log X ^ n) m (index T hp) (index_inj T hp)

theorem actual_class (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (ho : 0 < orient e β) (hβ : rootEq K β)
    (hs : Seed K N L C a b x₀ y₀) (hV : 0 < V)
    (hπ : Uniform K N e β (anchor β a b C) t η (fixedMod L C e β) V) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    let H := (X:ℝ)/dilation K η e β
    let d := denoms A B e β
    let G := fixedGate d A L C a b (2*rowBound K e β*X) t η H
    let U := region β L C a b t η H
    let z := smallCut P X
    ClassControl K N A e (rows K e β) d G (anchor β a b C) U X (sift N z) z.primesLE
      (scale X) (V*(X:ℝ)^2) z ((X:ℝ)^2/Real.log X ^ (logDegree P*3+9))
      (mother U (anchor β a b C) (normCut e X) (fixedMod L C e β) (lift β (x₀,y₀))) := by
  filter_upwards [budget_scale P hV, ReciprocalSums.MeanValues.Lattice.log_eventually 2,
    hπ (logDegree P) (logDegree P*3+9),whole_scale ht ho hβ L C a b] with X hb hL hc hsz
  let z := smallCut P X
  have hsieve (p : ℕ) (hp : p ∈ sift N z) :
      ReciprocalSums.Arithmetic.Local.good K p ∧ (p:ℝ) ≤ z ∧ ¬p∣N := by
    obtain ⟨hp,h19,hn⟩ := mem_filter.mp hp
    obtain ⟨he,hp'⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨hp',h19,unramified hl hp' hn⟩,by exact_mod_cast he,hn⟩
  have hlog : 0 < Real.log X := by linarith
  obtain ⟨h2,hsmall,hpos,hnorm,hwidth,hweight⟩ := hb
  obtain ⟨hH,hsize⟩ := hsz
  refine ⟨?_,?_,fun _ hw _ hp hn => mother_unit hE hl ht ho hβ hH hs hw hp hn,
    hsieve,Finset.filter_subset _ _,(fun p hp => (Nat.mem_primesLE.mp hp).2),h2,hsmall,
    by positivity,hpos,hnorm,by positivity,hweight,?_⟩
  · intro w hw
    obtain ⟨⟨-,hα⟩,hpr,hgen,-⟩ := mother_mem.mp hw
    exact ⟨hα,hgen,hpr⟩
  · intro w hw
    have hα := (mother_mem.mp hw).1.2
    exact region_rows hl ht hH ho hα (row_le K e β) (hsize _ hα).1
  · intro T hT hbound
    have hp (p : ℕ) (hp : p ∈ T) : p.Prime := (hsieve p (hT hp)).1.1
    have hlg : Large N (index T hp) :=
      fun i => ⟨(hsieve i.val (hT i.property)).2.2,(hsieve i.val (hT i.property)).1.2.1⟩
    exact cell_bridge hE hl ho hβ ht hH hs (fun α h => (hsize α h).1)
      T hp hlg (hc T hp hlg ((Nat.cast_le.mpr hbound).trans hwidth))

end ReciprocalSums.PrimesInNumberFields
