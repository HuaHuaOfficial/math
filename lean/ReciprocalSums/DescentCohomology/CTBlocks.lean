import ReciprocalSums.DescentCohomology.CTAttach

/-!
# A finite, noninterpolated replacement for a single bounded measure

Any length k of *simultaneous* primitive tests for one integral sheet
suffices. The sheet and all chosen heights may change with k.
At the center we need agreement only to precision 2^k, even up to a
change of unit. Independent isolated-height sheets would not suffice.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace ReciprocalSums.EllipticCurves.Horizontal
open IsLocalRing PowerSeries
open scoped Classical

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {L W : Sheet O} {W₀ : PowerSeries O} {k d : ℕ}

def blocks (L : Sheet O) (W₀ : PowerSeries O) (d : ℕ) : Prop :=
  ∀ k : ℕ, d<k → ∃ (W : Sheet O) (f : ℕ→ℕ),
    StrictMono f ∧
    (∀ i<k, testMap (test X (f i)) L ∣ testMap (test X (f i)) W) ∧
    edgeOrder (edge W)≤d ∧
    ∃ u : PowerSeries O, IsUnit u ∧ (2:PowerSeries O)^k ∣ W₀*u-constantCoeff W

private theorem one_factor (h₂ : (2:O)∈maximalIdeal O) (n : ℕ) :
    constantCoeff (test X n : Sheet O)=2 ∧
      X ∣ PowerSeries.map (residue O) (edge (test X n : Sheet O)) := by
  have h2 : (2:ResidueField O)=0 := by
    simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h₂
  have hc : constantCoeff (test X n : Sheet O)=2 := by
    rw [test,map_add,map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow,one_add_one_eq_two]
  refine ⟨hc,?_⟩
  rw [X_dvd_iff,constant_map,edge,constant_map,hc,map_ofNat,map_ofNat,h2]

private theorem block_factor {π : Sheet O} (h₂ : (2:O)∈maximalIdeal O)
    (h : Transverse π X L) {f : ℕ→ℕ} (hf : StrictMono f)
    (hc : ∀ i<k, belongs (test X (f i)) L W) :
    ∃ Q : Sheet O, constantCoeff Q=2^k ∧
      X^k ∣ PowerSeries.map (residue O) (edge Q) ∧ belongs Q L W := by
  induction k generalizing f W with
  | zero => exact ⟨1,by simp,by simp,1*W,0,by ring⟩
  | succ k ih =>
    obtain ⟨a,b,he⟩ := hc 0 (by omega)
    have hs : StrictMono (fun i:ℕ => f (i+1)) :=
      fun _ _ hij => hf (Nat.succ_lt_succ hij)
    have h' (i:ℕ) (hi : i<k) : belongs (test X (f (i+1))) L a := by
      obtain ⟨c,y,hg⟩ := hc (i+1) (by omega)
      exact h.cancel_test (hf (Nat.zero_lt_succ i))
        ⟨c,y-b,by linear_combination hg - he⟩
    obtain ⟨Q,hQ,hx,u,v,ha⟩ := ih hs h'
    obtain ⟨he₀,hx₀⟩ := one_factor h₂ (f 0)
    refine ⟨Q*test X (f 0),?_,?_,u,b+test X (f 0)*v,?_⟩
    · rw [map_mul,hQ,he₀,pow_succ]
    · rw [map_mul,map_mul,pow_succ]
      exact mul_dvd_mul hx hx₀
    linear_combination he + test X (f 0)*ha

private theorem block_unit {Q a b : Sheet O}
    (hk : d<k) (he : W=Q*a+L*b)
    (hx : X^k ∣ PowerSeries.map (residue O) (edge Q))
    (hl : (d:ENat) ≤ edgeOrder (edge L)) (hw : edgeOrder (edge W) ≤ d) :
    IsUnit b := by
  by_contra hb
  have hy : X ∣ PowerSeries.map (residue O) (edge b) := by
    rw [X_dvd_iff,constant_map,residue_eq_zero_iff]
    change ¬ IsUnit (constantCoeff (edge b))
    rwa [←isUnit_iff_constantCoeff,edge_unit]
  have h' : X^d ∣ PowerSeries.map (residue O) (edge L) :=
    X_pow_dvd_iff.mpr (nat_le_order_iff.mp hl)
  have hW : X^(d+1) ∣ PowerSeries.map (residue O) (edge W) := by
    rw [he,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
    apply dvd_add
    · exact ((pow_dvd_pow X hk).trans hx).trans (dvd_mul_right _ _)
    rw [pow_succ]
    exact mul_dvd_mul h' hy
  have hd : (↑(d+1:ℕ) : ENat) ≤ edgeOrder (edge W) :=
    nat_le_order_iff.mpr (X_pow_dvd_iff.mp hW)
  exact Nat.not_succ_le_self d (by exact_mod_cast hd.trans hw)

private theorem krull_two (h₂ : (2:O)∈maximalIdeal O) {A B : PowerSeries O}
    (hs : ∀ k : ℕ, d<k → ∃ b, (2:PowerSeries O)^k ∣ B-A*b) :
    A ∣ B := by
  let R := PowerSeries O
  let I := Ideal.span ({A} : Set R)
  let M := R ⧸ I
  have hA : Ideal.Quotient.mk I A = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton A))
  have hm : Ideal.Quotient.mk I B ∈
      ⨅ k : ℕ, (maximalIdeal R ^ k) • (⊤ : Submodule R M) := by
    apply (Submodule.mem_iInf _).mpr
    intro k
    obtain ⟨b,hb⟩ := hs (k+d+1) (by omega)
    obtain ⟨a,ha⟩ := (pow_dvd_pow (2:PowerSeries O) (by omega : k≤k+d+1)).trans hb
    rw [(sub_eq_iff_eq_add.mp ha),map_add,map_mul,map_mul,hA,zero_mul,add_zero]
    have hz : (2:R)∈maximalIdeal R := by
      change ¬ IsUnit (2:PowerSeries O)
      rw [isUnit_iff_constantCoeff,map_ofNat]
      exact h₂
    change ((2:R)^k) • (Ideal.Quotient.mk I a) ∈ _
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hz k) (Submodule.mem_top)
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',
    Submodule.mem_bot] at hm
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)

variable [CharZero O]

theorem blocks.units (h : blocks L W₀ d) (h₂ : (2:O)∈maximalIdeal O)
    (hL : PowerSeries.map (residue O) (constantCoeff L)≠0)
    (hl : (d:ENat) ≤ edgeOrder (edge L)) :
    ∃ u : PowerSeries O, IsUnit u ∧ W₀=constantCoeff L*u := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ht,e,he⟩ := ramification hπ h₂
  have htr := power_transverse (PowerSeries.map (residue O))
    (lift_kernel _ (residue_kernel hπ))
    (fun h => hπ.ne_zero (C_injective (h.trans (map_zero C).symm)))
    (by simpa only [map_ofNat] using map_dvd C ht)
    ⟨e,by simpa only [map_ofNat,map_pow] using map_dvd C he⟩ hL
  have approx (k:ℕ) (hk:d<k) :
      ∃ v : (PowerSeries O)ˣ, (2:PowerSeries O)^k ∣ W₀-constantCoeff L*v := by
    obtain ⟨W,f,hf,hc,hw,u,hu,a,ha⟩ := h k hk
    have hs (i:ℕ) (hi:i<k) : belongs (test X (f i)) L W := by
      obtain ⟨e,he⟩ := clear_test (hc i hi)
      exact htr.satTwoPow he
    obtain ⟨Q,hQ,hx,r,b,hb⟩ := block_factor h₂ htr hf hs
    have hi := (block_unit hk hb hx hl hw).map constantCoeff
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨v,hv⟩ := hi
    rw [hb,map_add,map_mul,map_mul,hQ,←hv] at ha
    refine ⟨v*u⁻¹,(a+constantCoeff r)*↑u⁻¹,?_⟩
    rw [Units.val_mul]
    linear_combination (↑u⁻¹:PowerSeries O)*ha - W₀*(Units.mul_inv u)
  have ha : constantCoeff L∣W₀ := by
    refine krull_two (d:=d) h₂ ?_
    intro k hk
    obtain ⟨u,hu⟩ := approx k hk
    exact ⟨u,hu⟩
  have hb : W₀∣constantCoeff L := by
    refine krull_two (d:=d) h₂ ?_
    intro k hk
    obtain ⟨u,a,hu⟩ := approx k hk
    refine ⟨↑u⁻¹,-a*↑u⁻¹,?_⟩
    linear_combination -(↑u⁻¹:PowerSeries O)*hu - constantCoeff L*(Units.mul_inv u)
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd ha hb
  exact ⟨u,u.isUnit,hu.symm⟩

end ReciprocalSums.EllipticCurves.Horizontal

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
theorem Diagram.on_blocks {d a : ℕ} (hτ : χ τ ≠ 1)
    (h₂ : (2:O) ∈ maximalIdeal O) (ι : ℤ_[2] →+* O)
    {J I : Type} [Fintype J] [DecidableEq J] {V : Ultrafilter I}
    {S : I → (J → Sheet ℤ_[2]) → Prop}
    (hrec : Recorded V S (d+16) a) (D : Board J)
    (hD : genuine V S D)
    (hcenter : coeff a (ReciprocalSums.DescentCohomology.Nine.residual D.det)=1)
    (hB : blocks (scalarSeries ι D.det) W₀ (d+16))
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
  have hl : (↑(d+16:ℕ) : ENat) ≤ edgeOrder (edge (scalarSeries ι D.det)) := by
    exact nat_le_order_iff.mpr fun i hi =>
      (ReciprocalSums.DescentCohomology.Station.transport h₂ ι i).mpr (X_pow_dvd_iff.mp (hrec.1 _ hm) i hi)
  have hs := scalar_nonvanishing ι hL
  obtain ⟨q,hq,hq'⟩ := hB.units h₂ hs hl
  have hn : (strict A u ℓ c).det ≠ 0 := by
    intro h
    apply hs
    rw [h,mul_zero] at hd
    rw [hσ (hd.trans (map_zero _).symm),map_zero]
  refine Diagram.from_subgroup hτ had hz hn ?_ j hj P g hg b he
  have hj' : β*(ℓ ⬝ᵥ z)^2 = α*(strict A u ℓ c).det*σ q := by
    rw [←hx,hq',map_mul,hd]
  obtain ⟨v,hv⟩ := hb
  refine ⟨↑v⁻¹ * α * σ q,(v⁻¹.isUnit.mul ha).mul (hq.map σ),?_⟩
  rw [←hv] at hj'
  calc
    _ = (↑v⁻¹:R) * (v*(ℓ ⬝ᵥ z)^2) := by rw [←mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [hj']; ring

end ReciprocalSums.EllipticCurves.Center
end
