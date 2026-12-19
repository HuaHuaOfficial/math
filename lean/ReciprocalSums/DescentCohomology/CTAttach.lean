import ReciprocalSums.DescentCohomology.CTSeed
import ReciprocalSums.Diophantine.SwitchCenter

/-!
# Reading an actual limiting determinant and a first nonzero residue

The selected witness minor need not generate the ideal of all limiting
minors. We prove the comparison on the selected determinant itself;
the unrelated arithmetic inputs in the central criterion are retained
for that same determinant. If a generator is given, it can replace it.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.DescentCohomology.Station
open PowerSeries Filter Matrix IsLocalRing
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Glue ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J]
    {I : Type} {V : Ultrafilter I} {P : I → (J → Nine.Sheet) → Prop}
    {d h : ℕ} {L : Nine.Sheet}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem moved (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O) (x : ℤ_[2]) :
    residue O (ι x)=0 ↔ PadicInt.toZMod x=0 := by
  rw [residue_eq_zero_iff,←RingHom.mem_ker,PadicInt.ker_toZMod]
  constructor
  · intro hx
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
    exact fun hu => hx (hu.map ι)
  · intro hx
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,Nat.cast_ofNat] at hx
    obtain ⟨y,hy⟩ := hx
    rw [hy,map_mul,map_ofNat]
    exact Ideal.mul_mem_right _ _ h₂

theorem transport (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O) (i : ℕ) :
    coeff i (PowerSeries.map (residue O)
      (ReciprocalSums.EllipticCurves.Horizontal.edge (scalarSeries ι L)))=0 ↔
      coeff i (under (Glue.edge L))=0 := by
  rw [coeff_map,ReciprocalSums.EllipticCurves.Horizontal.edge,coeff_map,scalarSeries,coeff_map,
    constant_map,under,Glue.edge,coeff_map,coeff_map]
  exact moved h₂ ι _

theorem upper (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    (hl : X^d ∣ under (Glue.edge L)) (hr : coeff d (under (Glue.edge L))≠0) :
    edgeOrder (ReciprocalSums.EllipticCurves.Horizontal.edge (scalarSeries ι L))=d := by
  apply order_eq_nat.mpr
  exact ⟨mt (transport h₂ ι d).mp hr,fun i hi =>
    (transport h₂ ι i).mpr (X_pow_dvd_iff.mp hl i hi)⟩

theorem directly (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    (hrec : Recorded V P d h) :
    ∃ R, genuine V P R ∧ R.det ∈ minors V P ∧
      edgeOrder (ReciprocalSums.EllipticCurves.Horizontal.edge (scalarSeries ι R.det))=d ∧
      coeff h (Nine.residual R.det)=1 ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff R.det)≠0 := by
  obtain ⟨hl,R,hr,hd,ht,hn⟩ := hrec
  have hm : R.det ∈ minors V P := Ideal.subset_span
    (show R.det ∈ {w | ∃ A, genuine V P A ∧ w=A.det} from ⟨R,hr,rfl⟩)
  exact ⟨R,hr,hm,upper h₂ ι (hl _ hm) (by rw [hd]; exact one_ne_zero),ht,hn⟩

theorem generator (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    (hrec : Recorded V P d h) (hm : L ∈ minors V P)
    (hd : ∀ R, genuine V P R → L ∣ R.det) :
    PowerSeries.map (residue ℤ_[2]) (constantCoeff L)≠0 ∧
      edgeOrder (ReciprocalSums.EllipticCurves.Horizontal.edge (scalarSeries ι L))=d := by
  obtain ⟨hl,R,hr,hc,_,hn⟩ := hrec
  obtain ⟨B,hB⟩ := hd R hr
  refine ⟨?_,upper h₂ ι (hl _ hm) ?_⟩
  · intro he
    rw [hB,map_mul,map_mul,he,zero_mul] at hn
    exact hn rfl
  intro he
  have hv : X^(d+1) ∣ under (Glue.edge L) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h | h
    · exact h.symm ▸ he
    exact X_pow_dvd_iff.mp (hl _ hm) i h
  rw [hB,map_mul,map_mul] at hc
  have hz := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hv (under (Glue.edge B))) d (by omega)
  exact one_ne_zero (hc.symm.trans hz)

/-- In passing to the analytic limit the other residue coefficients are
irrelevant; the coefficient itself may vary in a residue field. -/
theorem visible {O' : Type} [CommRing O'] [IsLocalRing O']
    {D : I → PowerSeries O} {W : PowerSeries O'}
    (hD : ∀ᶠ i in V, edgeOrder (D i)=d)
    (hW : ∀ᶠ i in V, residue O' (coeff d W)=0 →
        residue O (coeff d (D i))=0) :
    edgeOrder W ≤ d := by
  obtain ⟨i,h₁,h₂⟩ := (hD.and hW).exists
  rw [edgeOrder,order_eq_nat] at h₁
  rw [edgeOrder]
  apply order_le
  rw [coeff_map]
  exact mt h₂ (by rw [←coeff_map]; exact h₁.1)

end ReciprocalSums.DescentCohomology.Station

namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing

/-- The scalar normalisation before inverting 2 need not be primitive.
In particular its exponent need not be known or uniform in n. -/
theorem high_clear {O : Type} [CommRing O] {L W : Sheet O}
    (hs : ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
      testMap (test X n) L ∣ testMap (test X n) (2^k*W)) : HighTests L W := by
  intro N
  obtain ⟨n,hn,k,hk⟩ := hs N
  obtain ⟨s,hs⟩ := clear_test hk
  rw [←mul_assoc,←pow_add] at hs
  exact ⟨n,hn,test_of_clear hs⟩

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {L : Sheet ℤ_[2]} {W : Sheet O} {d : ℕ}

theorem compare_squares
    (h₂ : (2:O)∈maximalIdeal O) (ι : ℤ_[2]→+*O)
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    {k : ℕ} (hB : SquareSystems h₂ ι L (2^k*W))
    (he : edgeOrder (edge (scalarSeries ι L))=d)
    (hw : edgeOrder (edge W)≤d) :
    HighTests (scalarSeries ι L) W ∧ EdgeComparison (scalarSeries ι L) W := by
  constructor
  · have hh := high_of_characters h₂
      (horizontal_of_d2 h₂ ι hL (d2_of_systems h₂ ι hL hB))
    apply high_clear
    intro N
    obtain ⟨n,hn,h⟩ := hh N
    exact ⟨n,hn,k,h⟩
  exact ⟨1,edge (scalarSeries ι L),edge W,one_ne_zero,(one_mul _).symm,(one_mul _).symm,
    by simp [he],hw.trans_eq he.symm⟩

end ReciprocalSums.EllipticCurves.Horizontal

namespace ReciprocalSums.EllipticCurves.Center
open Horizontal IsLocalRing Matrix Module PowerSeries ReciprocalSums.Selmer
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {W : Sheet O} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {u ℓ z : Fin n → R} {c : R}
    {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

open ReciprocalSums.DescentCohomology.Station

/-- The two residual bounds do not establish the remaining arithmetic
conditions. All of them must concern this very same limiting minor. -/
theorem Diagram.on_minor {d a k : ℕ} (hτ : χ τ ≠ 1)
    (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    {J I : Type} [Fintype J] [DecidableEq J] {V : Ultrafilter I}
    {S : I → (J → Sheet ℤ_[2]) → Prop}
    (hrec : Recorded V S (d+16) a) (D : Board J)
    (hD : genuine V S D)
    (hbit : coeff (d+16) (ReciprocalSums.DescentCohomology.Glue.under (ReciprocalSums.DescentCohomology.Glue.edge D.det))=1)
    (hcenter : coeff a (ReciprocalSums.DescentCohomology.Nine.residual D.det)=1)
    (hB : SquareSystems h₂ ι D.det (2^k*W))
    (hw : edgeOrder (edge W) ≤ ↑(d+16:ℕ))
    (σ : PowerSeries O →+* R) (hσ : Function.Injective σ)
    {α β : R} (ha : IsUnit α) (hb : IsUnit β)
    (hd : σ (constantCoeff (scalarSeries ι D.det)) = α*(strict A u ℓ c).det)
    (hx : σ (constantCoeff W) = β*(ℓ ⬝ᵥ z)^2)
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
  have hr := ReciprocalSums.DescentCohomology.Station.upper h₂ ι (hrec.1 _ hm) (by rw [hbit];exact one_ne_zero)
  obtain ⟨h₁,h₂'⟩ := compare_squares h₂ ι hL hB hr hw
  exact Diagram.from_series hτ h₂ (scalar_nonvanishing ι hL) h₁ h₂'
    σ hσ ha hb hd hx had hz j hj P g hg b he

end ReciprocalSums.EllipticCurves.Center
end
