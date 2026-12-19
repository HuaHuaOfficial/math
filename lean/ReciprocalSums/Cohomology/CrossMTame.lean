import ReciprocalSums.Cohomology.CrossMMod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.DescentCohomology.First (away Separated)
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine NumberField
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N r : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    {s v : Γ K → ℕ} {x : Strict m₀ m₁ ρ s v I F a b n}
section Tame
open ReciprocalSums.Primary
open ReciprocalSums.DescentCohomology.Spread (axis axis_coc axis_off axis_at axis_flip away_out)
variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {δ ω α x₀ : 𝓞 K} {γ : GI} {j : ℕ}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit r}
    [Fact p.Prime] {f : 𝓞 K →+* ZMod p}

theorem tame_four (z : RadicalFrame m₀ m₁)
    (hψ : Signed p w ψ) (hop : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) (eN : N=∏ q ∈ S,q)
    (hp : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x₀)
    (hb : ScalarBound f (ψ.comp ρ)) (hj : j+4<2^r)
    (x : Strict m₀ m₁ ρ s (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) (away ρ (N*p)) F a b (j+4))
    (h : (2:ℕ) • x=0) (ht : T x=0) : (U^4) x=0 := by
  let y := fun σ i => modTwo x h σ 0 i
  have ho (w : Bool) (σ : Γ K) : X^(j+1) ∣ axis (signs z) w y (j+4) σ := by
    have hc' : CocTo (j+4) (series (ψ.comp ρ)) (axis (signs z) w y (j+4)) :=
      axis_coc (signs z) w y _ (fun i => modTwo_loc 0 i)
        (fun τ i hi => modTwo_zero (x.property.2.1 _ _ _ (.inr hi))) (modTwo_mul z h ht)
    have hu : ∀ τ∈away ρ (N*p),axis (signs z) w y (j+4) τ=0 :=
      fun τ hτ => axis_off _ _ _ _ (fun i => modTwo_zero
        (by rw [x.property.2.2.2.1 τ hτ];rfl))
    have hh := hψ.old_bound hop he hc hθ hS hp hb F hj 0 hc' (away_out hS eN hu)
      (fun τ l _ => by
        rw [mul_zero,axis_off _ _ _ _ (fun i => modTwo_zero
          (by rw [x.property.2.2.2.2.1];rfl))]) σ
    simpa only [mul_zero,sub_zero] using hh
  apply Subtype.ext
  funext σ i l
  rw [u_power]
  by_cases hi : i=0
  · subst i
    by_cases hl : l+4≤j+4
    · suffices hy : y σ (l+4)=0 from congrArg Subtype.val hy
      apply (signs z).injective
      funext w
      have h₀ := X_pow_dvd_iff.mp (ho w σ) (j+4-(l+4)) (by omega)
      rw [axis_flip _ _ _ _ _ hl] at h₀
      rw [map_zero]; exact h₀
    exact x.property.2.1 σ _ _ (.inr (lt_of_not_ge hl))
  exact frozen x ht σ _ _ (Nat.pos_of_ne_zero hi)

end Tame
end ReciprocalSums.CrossPrime.Triad.Spread
