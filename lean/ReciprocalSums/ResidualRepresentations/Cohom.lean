import ReciprocalSums.ResidualRepresentations.Diagonal

/-!
# Strict cohomology and its reduction maps

All truncated coboundaries lie in the cycle group, including arbitrary
higher coefficients. The strict cohomology transition dies after eight
degrees.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι cuts_exists)
open ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {P : Γ K → PS} {n j : ℕ}
  {F : K →+* ℚ_[2]} {I : Set (Γ K)}

theorem turn_agree (P : Γ K → PS) (σ : Γ K) {v w : Vector m D}
    (h : ∀ i ≤ n, v i=w i) (j : ℕ) (hj : j≤n) : turn P σ v j=turn P σ w j := by
  apply Finset.sum_congr rfl
  intro k _
  rw [h (j-k) (by omega)]

theorem all_boundaries [CharZero K] (hm : m≠0) (hl : m≠1) (hd : D≠0) (hp : ActTo n P)
    (hi : ∀ τ ∈ I, ∀ v : Vector m D, turn P τ v=v) :
    boundaries m D P n ≤ cycles m D P I F n := by
  intro x hx
  obtain ⟨hc,hu,_⟩ := diagonal (F:=F) hm hl hd hp hi x.2
  change ∀ σ, ∀ i ≤ n, x.1 σ i=boundary P x.2 σ i at hx
  refine ⟨fun i h => ⟨?_,?_⟩,?_,fun σ => hx _⟩
  · intro σ
    filter_upwards [(hc i h).1 σ] with τ ht
    exact (hx τ i h).trans (ht.trans (hx σ i h).symm)
  · intro σ τ
    rw [hx (σ*τ) i h,hx σ i h,turn_agree _ _ (hx τ) i h]
    exact (hc i h).2 σ τ
  intro τ hτ i h
  exact (hx τ i h).trans (hu τ hτ i h)

variable {L : IntermediateField ℚ AA} {u : ℚ} {r : ℕ}
    {w : AA ≃ₐ[L] Ω L} {ρ : Γ L →* L.fixingSubgroup} {S : Finset ℕ}
    {a : L.fixingSubgroup} {ψ : L.fixingSubgroup →* Digit n} {ξ : Γ L →* Digit n}

def StrictControl (u : ℚ) (ρ : Γ L →* L.fixingSubgroup) (r : ℕ) (S : Finset ℕ)
    (ξ : Γ L →* Digit n) : Prop :=
  let P := series ξ
  let I := outside ρ r S
  ∀ (E : L), E≠0 → ∀ (F : L →+* ℚ_[2]) (i : ℕ), i<2^n →
    boundaries (u:L) E P i ≤ cycles (u:L) E P I F i ∧
    ∀ (j : ℕ) (h : j+8 ≤ i),
      trim (m:=(u:L)) (D:=E) (P:=P) (I:=I) (F:=F) (show j ≤ i by omega)=0

theorem Detects.control (h : Detects u ρ r S (ψ.comp ρ))
    (hm : 0<u) (hl : u<1) (he : Intertwines w ρ) (hc : Continuous ρ)
    (hs : divisors (u.den*u.num.natAbs) ⊆ S) (hψ : Signed r a ψ) :
    StrictControl u ρ r S (ψ.comp ρ) := by
  intro E hE F i hi
  have hm' : (u:L)≠0 := by exact_mod_cast hm.ne'
  have hl' : (u:L)≠1 := by exact_mod_cast hl.ne
  have hx : Continuous (ψ.comp ρ) := hψ.1.comp hc
  refine ⟨all_boundaries hm' hl' hE (action_to hx hi) (off_fixed hm hl he hs hψ hE),?_⟩
  intro j hj
  apply AddMonoidHom.ext
  intro x
  rw [←trim_trans hj (show j≤j+8 by omega),h.zero hE F (hj.trans_lt hi)]
  rfl

end ReciprocalSums.ResidualRepresentations
