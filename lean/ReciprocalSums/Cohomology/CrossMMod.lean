import ReciprocalSums.Cohomology.CrossMSpread
import ReciprocalSums.Cohomology.CrossMSigns
import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.DescentCohomology.CTBridge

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

open ReciprocalSums.DescentCohomology.Spread (axis axis_coc axis_off axis_at axis_flip)
open CTSplit (GeomTwo)
def modTwo (x : Strict m₀ m₁ ρ s v I F a b n) (h : (2:ℕ) • x=0)
    (σ : Γ K) (i j : ℕ) : GeomTwo m₀ m₁ :=
  ⟨x.val σ i j, congrArg (fun z : Strict m₀ m₁ ρ s v I F a b n => z.val σ i j) h⟩

theorem modTwo_zero {h : (2:ℕ) • x=0} {σ : Γ K} {i j : ℕ}
    (hx : x.val σ i j=0) : modTwo x h σ i j=0 := Subtype.ext hx

theorem modTwo_add (z : RadicalFrame m₀ m₁) (h : (2:ℕ) • x=0) (hu : U x=0)
    (σ τ : Γ K) (i : ℕ) :
    modTwo x h (σ*τ) i 0 = modTwo x h σ i 0 +
      ∑ l ∈ Finset.range (b+1), (s σ).choose l • modTwo x h τ (i+l) 0 := by
  apply Subtype.ext
  change x.val (σ*τ) i 0=x.val σ i 0+(byTwo (Geom m₀ m₁)).ker.subtype
    (∑ l ∈ Finset.range (b+1), (s σ).choose l • modTwo x h τ (i+l) 0)
  rw [x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,only_anti x hu,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_nsmul,geom_fixed_of_two (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne' (x.val τ (i+l) 0)
    (by rw [←two_smul ℕ];exact (modTwo x h τ (i+l) 0).property) (ρ σ).val]
  rfl

theorem modTwo_mul (z : RadicalFrame m₀ m₁) (h : (2:ℕ) • x=0) (ht : T x=0)
    (σ τ : Γ K) (j : ℕ) :
    modTwo x h (σ*τ) 0 j = modTwo x h σ 0 j +
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • modTwo x h τ 0 (j+l) := by
  apply Subtype.ext
  change x.val (σ*τ) 0 j=x.val σ 0 j+(byTwo (Geom m₀ m₁)).ker.subtype
    (∑ l ∈ Finset.range (n+1), (v σ).choose l • modTwo x h τ 0 (j+l))
  rw [x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,only_tame x ht,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_nsmul,geom_fixed_of_two (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne' (x.val τ 0 (j+l))
    (by rw [←two_smul ℕ];exact (modTwo x h τ 0 (j+l)).property) (ρ σ).val]
  rfl

theorem modTwo_loc {h : (2:ℕ) • x=0} (i j : ℕ) : Loc (fun σ => modTwo x h σ i j) := by
  intro σ
  filter_upwards [x.property.2.2.1 i j σ] with τ ht
  exact Subtype.ext ht

def signs (z : RadicalFrame m₀ m₁) : GeomTwo m₀ m₁ ≃+ (Bool→ZMod 2) :=
  CTSplit.signs (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne'

open ReciprocalSums.DescentCohomology.Tame
def on_old (z : RadicalFrame m₀ m₁) (h : (2:ℕ) • x=0) (hu : U x=0)
    (ho : ∀ σ∈away ρ N,x.val σ=0) (w : Bool) :
    Scalar b (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F := by
  let y := fun σ i => modTwo x h σ i 0
  refine ⟨axis (signs z) w y b,axis_coc (signs z) w y s (fun i => modTwo_loc i 0)
    (fun σ i hi => modTwo_zero (x.property.2.1 _ _ _ (.inl hi))) (modTwo_add z h hu),?_,?_,?_⟩
  · exact fun σ hσ => axis_off _ _ _ σ (fun i => modTwo_zero (by rw [ho σ hσ];rfl))
  · exact fun σ => axis_off _ _ _ _ (fun i => modTwo_zero
      (by rw [x.property.2.2.2.2.1];rfl))
  intro σ j hj
  rw [axis,coeff_mk,ite_eq_right (not_le.mpr hj)]

section Old
variable {K₁ : IntermediateField ℚ AA} [NumberField K₁]
    {Q : ReciprocalSums.DescentCohomology.First.OddPlaces K₁ N → Ideal ZI} {g : ReciprocalSums.DescentCohomology.First.OddPlaces K₁ N → Γ K}
    {e : ReciprocalSums.DescentCohomology.First.OddPlaces K₁ N → ReciprocalSums.DescentCohomology.First.OddPlaces K₁ N} {σ : Γ K}
    {y : Strict m₀ m₁ ρ (ReciprocalSums.DescentCohomology.Artin.project (dir ρ θ d)) v I F a (b+1) n}

theorem pair_reading (z : RadicalFrame m₀ m₁) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ho : ∀ v∈away ρ N, y.val v=0) (w : Bool) :
    ∃ c : ReciprocalSums.DescentCohomology.First.Strict ρ (bit ρ θ) N F,
      (∀ t, ReciprocalSums.DescentCohomology.Label.value c t=signs z (modTwo y h t 0 0) w) ∧
      (∀ t, c.val.val.1 t=signs z (modTwo y h t 1 0) w) := by
  let r := on_old z h hu ho w
  obtain ⟨c,hr⟩ := topPair_onto he hc hθ hd hN hs hz b r
  refine ⟨c,fun t => ?_,fun t => ?_⟩
  · have ht := congrArg (fun y => y.val t) hr
    change X^b * shape (c.val.val.1 t) (c.val.val.2 t)=
      axis (signs z) w (fun σ i => modTwo y h σ i 0) (b+1) t at ht
    have h₁ := congrArg (coeff (1+b)) ht
    rw [coeff_X_pow_mul,shape1,axis_at _ _ _ _ _ (by omega),
      show b+1-(1+b)=0 by omega] at h₁
    exact h₁
  have ht := congrArg (fun y => y.val t) hr
  change X^b * shape (c.val.val.1 t) (c.val.val.2 t)=
    axis (signs z) w (fun σ i => modTwo y h σ i 0) (b+1) t at ht
  have h₁ := congrArg (coeff (0+b)) ht
  rw [coeff_X_pow_mul,shape0,axis_at _ _ _ _ _ (by omega),
    show b+1-(0+b)=1 by omega] at h₁
  exact h₁

theorem pair_relation (z : RadicalFrame m₀ m₁) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hw : ReciprocalSums.DescentCohomology.Label.Deck σ ρ (bit ρ θ) N F Q g e)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ho : ∀ v∈away ρ N, y.val v=0)
    (j : ReciprocalSums.DescentCohomology.First.OddPlaces K₁ N) : y.val (g (e j)) 0 0=y.val (g j) 0 0+y.val (g j) 1 0 := by
  suffices hv : modTwo y h (g (e j)) 0 0=modTwo y h (g j) 0 0+modTwo y h (g j) 1 0 from
    congrArg Subtype.val hv
  apply (signs z).injective
  funext w
  obtain ⟨c,hc,ht⟩ := pair_reading z he hc hθ hd hN hs hz h hu ho w
  rw [map_add,Pi.add_apply,←hc,←hc,←ht]
  exact (hw.2 j).2 c

theorem pair_injective (z : RadicalFrame m₀ m₁) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hz' : ReciprocalSums.DescentCohomology.Label.Tests ρ (bit ρ θ) N F Q g)
    (h : (2:ℕ) • y=0) (hu : U y=0) (ht : T y=0)
    (ho : ∀ v∈away ρ N, y.val v=0) (hy : ∀ j, y.val (g j) 0 0=0) : y=0 := by
  apply Subtype.ext
  funext v i j
  by_cases hi : i=0
  · by_cases hj : j=0
    · subst i;subst j
      suffices he' : modTwo y h v 0 0=0 from congrArg Subtype.val he'
      apply (signs z).injective
      funext w
      obtain ⟨c,hc',_⟩ := pair_reading z he hc hθ hd hN hs hz h hu ho w
      let o : ReciprocalSums.DescentCohomology.First.Strict ρ (bit ρ θ) N F := ⟨0,fun _ _ => ⟨rfl,rfl⟩,rfl⟩
      have hv : c=o := by
        apply hz'.2.1.1
        funext j
        change ReciprocalSums.DescentCohomology.Label.value c (g j)=0
        rw [hc',modTwo_zero (hy j),map_zero];rfl
      rw [←hc',hv,map_zero]
      rfl
    exact narrow y hu _ i j (Nat.pos_of_ne_zero hj)
  exact frozen y ht _ i j (Nat.pos_of_ne_zero hi)

end Old
end ReciprocalSums.CrossPrime.Triad.Spread
