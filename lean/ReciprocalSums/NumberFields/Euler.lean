import ReciprocalSums.NumberFields.Reduction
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

/-- Euler cardinal in the maximal order, not in a quadratic suborder. -/
def phiE (E : Type) [Field E] [NumberField E] (m : ℕ) :=
  Nat.card ((Fibre E m)ˣ)

theorem phi_pos (hE : Module.finrank ℚ E = 2) (hm : 0 < m) : 0 < phiE E m := by
  let _ : Finite (Fibre E m) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  exact Nat.card_pos

def unitPred (M : Type*) [Monoid M] : Mˣ ≃ {x : M // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun v := v.property.unit
  left_inv u := Units.ext (by simp)
  right_inv v := Subtype.ext (by simp)

theorem unit_congr {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S) :
    Nat.card Rˣ = Nat.card Sˣ := by
  have h (a : R) : IsUnit a ↔ IsUnit (f a) := by
    refine ⟨fun h => h.map f,fun h => ?_⟩
    simpa using h.map f.symm
  exact Nat.card_congr ((unitPred R).trans
    ((f.toEquiv.subtypeEquiv (p:=IsUnit) (q:=IsUnit) h).trans (unitPred S).symm))

theorem phi_local (hE : Module.finrank ℚ E = 2) (ho : 0 < orient e β)
    (hβ : rootEq K β) [hp : Fact p.Prime] (hc : p.Coprime (orient e β).natAbs) :
    phiE E p = (ReciprocalSums.Arithmetic.Local.normUnit (K:ZMod p)).card := by
  let f := Equiv.ofBijective (descend β p) (descend_bijective hE ho hc)
  have he := f.subtypeEquiv (p:= fun z => ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) z ≠ 0)
    (q:=IsUnit) (fun z => (descend_unit hE ho hβ hc z).symm)
  have hh := Nat.card_congr (he.trans (unitPred _).symm)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
  exact hh.symm

theorem phi_mul (E : Type) [Field E] [NumberField E] (hc : m.Coprime k) :
    phiE E (m*k) = phiE E m*phiE E k := by
  have h : IsCoprime (gen (m:𝓞 E)) (gen (k:𝓞 E)) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr hc.cast
  have f := Ideal.quotientMulEquivQuotientProd _ _ h
  let g := (Ideal.quotEquivOfEq (gen_prod E m k)).trans f
  exact (unit_congr g).trans ((Nat.card_congr MulEquiv.prodUnits.toEquiv).trans
    (Nat.card_prod _ _))

theorem phi_prod (E : Type) [Field E] [NumberField E] (hi : Function.Injective s) :
    phiE E (modulus s) = ∏ i, phiE E (s i).val := by
  let f (i : ι) := gen ((s i).val:𝓞 E)
  have hc : Pairwise (fun i j => IsCoprime (f i) (f j)) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (Nat.Coprime.cast (coprime s hi hij))
  have he : (⨅ i, f i) = gen ((modulus s):𝓞 E) :=
    Ideal.iInf_span_singleton_natCast (R:=𝓞 E) (I:=fun i => (s i).val) (coprime s hi)
  let g := (Ideal.quotEquivOfEq he.symm).trans (Ideal.quotientInfRingEquivPiQuotient f hc)
  exact (unit_congr g).trans ((Nat.card_congr MulEquiv.piUnits.toEquiv).trans Nat.card_pi)

theorem exact_denominator (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ho : 0 < orient e β) (hβ : rootEq K β)
    (hi : Function.Injective s) (hs : Large N s) :
    phiE E (fixedMod L C e β * modulus s) =
      phiE E (fixedMod L C e β) * (unitSet s hi K).card := by
  have hc := fixed_coprime hl ho hβ hs
  rw [phi_mul E (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hc),phi_prod E hi,
    unitSet,card_residues]
  congr 1
  refine prod_congr rfl ?_
  intro i _
  have hd : (s i).val.Coprime (orient e β).natAbs :=
    (s i).property.coprime_iff_not_dvd.mpr (fun h => (hs i).1 (index_old hl ho hβ (s i).property h))
  exact phi_local hE ho hβ hd

end ReciprocalSums.PrimesInNumberFields
