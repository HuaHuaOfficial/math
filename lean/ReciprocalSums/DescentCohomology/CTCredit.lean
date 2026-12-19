import ReciprocalSums.DescentCohomology.CTLoss

/-!
# Signed primitive rows recover a single center after a variable dyadic loss
All arithmetic tests are on the same determinant.  At each requested
precision k, a *finite* tree of signed rows can be chosen afresh.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Horizontal.Loss
open IsLocalRing PowerSeries Switch
open scoped Classical

variable {O:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (maximalIdeal O) O] (h₂:(2:O)∈maximalIdeal O) (ι:ℤ_[2]→+*O)
  {L:Sheet ℤ_[2]} {W₀:PowerSeries O} {d:ℕ}

/-- It is enough to match the e+1 signed edge values at actual primitive
roots (not at the origin of a formal integral lifting). -/
theorem priced_from_rows
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (h : ∀ k:ℕ, d<k → ∃ (e N:ℕ) (g a:ℕ → ℕ → PowerSeries O) (f:ℕ→ℕ),
      children g a N ∧ StrictMono f ∧
      (∃ u : PowerSeries O, IsUnit u ∧ (2:PowerSeries O)^(k+e) ∣ 2^e*W₀*u-g 0 0) ∧
      (∀ i<e+1, d<2^(f i) ∧ ∃ B:PowerSeries O, edgeOrder B=d ∧
        specialize h₂ (f i) (edge (row (f i) (a (f i))))=2^e*specialize h₂ (f i) B) ∧
      ∀ i<k+e, f i<N ∧ ∃ b:ℕ, AtHeight h₂ ι (f i) L (2^b*row (f i) (a (f i)))) :
    priced (scalarSeries ι L) W₀ d := by
  intro k hk
  obtain ⟨e,N,g,a,f,hg,hf,h₀,hedge,ht⟩ := h k hk
  refine ⟨e,row N (g N),f,hf,?_,?_,?_⟩
  · intro i hi
    exact children.at_height h₂ ι hg (ht i hi).1 hL (ht i hi).2
  · intro i hi
    obtain ⟨hp,B,hB,hsp⟩ := hedge i hi
    refine ⟨hp,B,hB,?_⟩
    have hb := map_dvd edge (hg.test_dvd (ht i (by omega)).1)
    have he : edge (test X (f i) : Sheet O)=test X (f i) := by
      simp only [test,edge,map_add,map_pow,map_one,map_X]
    rw [he,map_sub] at hb
    have hc := (specialize_kernel h₂ (f i) _).mpr hb
    rw [map_sub,sub_eq_zero] at hc
    apply (specialize_kernel h₂ (f i) _).mp
    rw [map_sub,map_mul,map_pow,map_ofNat,hc,hsp,sub_self]
  rwa [hg.base]

end ReciprocalSums.EllipticCurves.Horizontal.Loss

namespace ReciprocalSums.EllipticCurves.Center
open Horizontal IsLocalRing Matrix Module PowerSeries ReciprocalSums.Selmer
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {W₀ : PowerSeries O} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}
    {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

open ReciprocalSums.DescentCohomology.Station

/-- The arithmetic hypotheses refer to this very same limiting minor.
No common global interpolating sheet is needed in this criterion. -/
theorem Diagram.on_credit {d a : ℕ} (hτ : χ τ ≠ 1)
    (h₂ : Irreducible (2:O)) (ι : ℤ_[2] →+* O)
    {J I : Type} [Fintype J] [DecidableEq J] {V : Ultrafilter I}
    {S : I → (J → Sheet ℤ_[2]) → Prop}
    (hrec : Recorded V S (d+16) a) (D : Board J)
    (hD : genuine V S D)
    (hcenter : coeff a (ReciprocalSums.DescentCohomology.Nine.residual D.det)=1)
    (hd₀ : coeff (d+16) (ReciprocalSums.DescentCohomology.Glue.under (ReciprocalSums.DescentCohomology.Glue.edge D.det))=1)
    (hB : Loss.priced (scalarSeries ι D.det) W₀ (d+16))
    (σ : PowerSeries O →+* R) (hσ : Function.Injective σ)
    {α β : R} (ha : IsUnit α) (hb : IsUnit β)
    (hd : σ (constantCoeff (scalarSeries ι D.det)) = α*(strict A u ℓ c).det)
    (hx : σ W₀ = β*(ℓ ⬝ᵥ z)^2)
    (had : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) ((ordinary m).HSel χ))
    (hj : Function.Injective j)
    (P : overQuadratic m χ) (g : Tate ((ordinary m).HSel χ))
    (hg : (ordinary m).HKummer χ P.val g)
    (b : ResidueField R)
    (he : j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)) :
    Diagram m χ := by
  have hm : D.det ∈ minors V S := Ideal.subset_span
    (show D.det ∈ {w | ∃ A, genuine V S A ∧ w=A.det} from ⟨D,hD,rfl⟩)
  have hL := ReciprocalSums.DescentCohomology.Spread.edge_nonzero hcenter
  have hs : edgeOrder (edge (scalarSeries ι D.det)) = ↑(d+16:ℕ) := by
    apply order_eq_nat.mpr
    exact ⟨fun he=>one_ne_zero <| hd₀.symm.trans ((ReciprocalSums.DescentCohomology.Station.transport h₂.not_isUnit ι _).mp he),
      fun i hi => (ReciprocalSums.DescentCohomology.Station.transport h₂.not_isUnit ι i).mpr
        (X_pow_dvd_iff.mp (hrec.1 _ hm) i hi)⟩
  have hb' := Loss.clear_denominators h₂ (scalar_nonvanishing ι hL) hs hB
  exact Diagram.on_blocks hτ h₂.not_isUnit ι hrec D hD hcenter hb' σ hσ ha hb hd hx had hz j hj P g hg b he

end ReciprocalSums.EllipticCurves.Center
end
