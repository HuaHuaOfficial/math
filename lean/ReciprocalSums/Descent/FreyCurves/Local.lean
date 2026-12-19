import ReciprocalSums.Descent.FreyCurves.Model

/-! Actual good or multiplicative reduction in the Mathlib DVR sense.
No appeal to modularity. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity WeierstrassCurve ZMod
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {E:WeierstrassCurve K} [W:WeierstrassCurve.IsIntegral R E]

lemma min_of_unit (h:valuation K (maximalIdeal R) E.Δ = 1 ∨
    valuation K (maximalIdeal R) E.c₄=1) : IsMinimal R E := by
  refine ⟨⟨by simp only [one_smul,W], ?_⟩⟩
  intro C hC _
  simp only [one_smul]
  let _ : WeierstrassCurve.IsIntegral R (C • E) := hC
  change (valuation_Δ_aux R (C • E)).val ≤ (valuation_Δ_aux R E).val
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral]
  rcases h with h|h
  · rw [h,←integralModel_Δ_eq R (C • E)]
    exact valuation_le_one _ _
  have h' : valuation K (maximalIdeal R) (C • E).c₄ ≤ 1 := by
    rw [←integralModel_c₄_eq R (C • E)]
    exact valuation_le_one _ _
  rw [variableChange_c₄,map_mul,map_pow,h,mul_one] at h'
  rw [variableChange_Δ,map_mul,map_pow]
  have he := pow_le_one₀ zero_le h' (n:=3)
  rw [←pow_mul] at he
  exact mul_le_of_le_one_left zero_le he

section
variable {p d X Y T U V:ℕ} [hp:Fact p.Prime] {m:ℚ}

def localModel (E:WeierstrassCurve ℤ) (p:ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] :=
  E.map (Int.castRingHom ℚ_[p])

instance (E:WeierstrassCurve ℤ) : WeierstrassCurve.IsIntegral ℤ_[p] (localModel E p) := by
  refine ⟨E.map (Int.castRingHom ℤ_[p]),?_⟩
  change E.map _ = (E.map _).map _
  rw [WeierstrassCurve.map_map]
  exact congrArg E.map (Subsingleton.elim _ _)

lemma val_nonzero {a:ℤ} (ha:(a:ZMod p)≠0) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (a:ℚ_[p]) = 1 := by
  rw [←map_intCast (algebraMap ℤ_[p] ℚ_[p])]
  apply le_antisymm (valuation_le_one _ _)
  apply not_lt.mp
  intro h
  have hn : (a:ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (valuation_lt_one_iff_mem _ _).mp h
  have hv : ¬IsUnit (a:ℤ_[p]) := hn
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr
    ((PadicInt.norm_int_lt_one_iff_dvd (p:=p) a).mp (PadicInt.not_isUnit_iff.mp hv)))

lemma good (E:WeierstrassCurve ℤ) (h:(E.Δ:ZMod p)≠0) :
    HasGoodReduction ℤ_[p] (localModel E p) := by
  have h' : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (localModel E p).Δ=1 := by
    rw [localModel,map_Δ]
    exact val_nonzero h
  let _ : IsMinimal ℤ_[p] (localModel E p) := min_of_unit (.inl h')
  exact ⟨h'⟩

lemma semistable (s:Frame d X Y T U V m) (p:ℕ) [Fact p.Prime] :
    HasGoodReduction ℤ_[p] (localModel (curve d X Y U V) p) ∨
    HasMultiplicativeReduction ℤ_[p] (localModel (curve d X Y U V) p) := by
  rcases control s p with h|h
  · exact .inl (good _ h)
  have hc : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (localModel (curve d X Y U V) p).c₄=1 := by
    rw [localModel,map_c₄]
    exact val_nonzero h
  let _ : IsMinimal ℤ_[p] (localModel (curve d X Y U V) p) := min_of_unit (.inr hc)
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R:=ℤ_[p]) (W:=localModel (curve d X Y U V) p) with hg|hm|ha
  · exact .inl hg
  · exact .inr hm
  exact (ha.additiveReduction.ne hc).elim

lemma good_two (s:Frame d X Y T U V m) :
    HasGoodReduction ℤ_[2] (localModel (curve d X Y U V) 2) :=
  good _ (at_two s)
end

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
