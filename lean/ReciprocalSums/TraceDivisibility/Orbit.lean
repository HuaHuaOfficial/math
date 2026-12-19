import ReciprocalSums.TraceDivisibility.Geom

/-! Absolute trace for an actual orbit over the selected companion.
Only the order of its partial trace matters, not its 2-adic primitivity.
The orbit action may permute a common integer multiple of the entries. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}


theorem anti_exact (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ)
    (P : Geom m) :
    P ∈ anti m χ ↔ (∃ T : Points m,base m T=P) ∧ (2:ℕ) • P=0 := by
  constructor
  · intro hp
    have hq : P ∈ overQuadratic m χ := by
      intro σ hσ
      rw [hp σ,ite_eq_left hσ]
    have he := (geometric_equality s hc.2.2.1 hc.2.2.2.2.1 P).mp hq
    obtain ⟨σ,hσ⟩ := hc.2.2.2.2.2.1
    have hr := ((act_fixed P).mpr he) σ
    have hf := hp σ
    rw [hr,ite_eq_right hσ] at hf
    exact ⟨he,by rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr hf⟩
  rintro ⟨he,ht⟩ σ
  rw [((act_fixed P).mpr he) σ]
  have hf : P= -P := add_eq_zero_iff_eq_neg.mp (by rwa [two_nsmul] at ht)
  split
  · rfl
  exact hf

variable {I : Type*} [Fintype I]

def OrbitAt (m : ℚ) (χ : Quad ℚ) (d : ℕ) (f : I → Geom m) : Prop :=
  ∀ σ : Γ ℚ, χ σ=1 → ∃ e : Equiv.Perm I, ∀ i, act m σ (d • f i) = d • f (e i)

def Partial (d : ℕ) (f : I → Geom m) : Geom m := ∑ i, d • f i
def Total (τ : Γ ℚ) (d : ℕ) (f : I → Geom m) : Geom m :=
  ∑ i, (d • f i + act m τ (d • f i))

omit hP in
theorem orbit_fixed {d : ℕ} {f : I → Geom m} (ho : OrbitAt m χ d f) :
    Partial d f ∈ overQuadratic m χ := by
  intro σ hσ
  obtain ⟨e,he⟩ := ho σ hσ
  change actHom m σ (∑ i, d • f i) = ∑ i, d • f i
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => he i)).trans (Equiv.sum_comp e (fun i => d • f i))

theorem total_double (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ)
    {d : ℕ} {f : I → Geom m} (ho : OrbitAt m χ d f) (τ : Γ ℚ) :
    Total τ d f = (2:ℕ) • Partial d f := by
  have he := (geometric_equality s hc.2.2.1 hc.2.2.2.2.1 _).mp (orbit_fixed ho)
  have ht : actHom m τ (Partial d f)=Partial d f := (act_fixed _).mpr he τ
  unfold Total
  rw [Finset.sum_add_distrib,two_nsmul]
  change Partial d f + ∑ i, actHom m τ (d • f i) = _
  rw [←map_sum]
  exact congrArg (Partial d f + ·) ht

theorem no_primitive_total (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ)
    {d : ℕ} {f : I → Geom m} (ho : OrbitAt m χ d f) (τ : Γ ℚ)
    {P : Points m} (ht : base m P=Total τ d f) : P∈doubled m := by
  obtain ⟨Q,hQ⟩ := (geometric_equality s hc.2.2.1 hc.2.2.2.2.1 _).mp (orbit_fixed ho)
  refine ⟨Q,?_⟩
  change (2:ℕ) • Q=P
  apply extend_inj χ m
  apply over_inj χ m
  rw [map_nsmul,map_nsmul,over_extend,hQ,over_extend,ht,total_double s hc ho]

theorem total_to_rank (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ)
    {d : ℕ} {f : I → Geom m} (ho : OrbitAt m χ d f) {τ : Γ ℚ}
    (ht : Total τ d f≠0) : RankHere m := by
  rw [total_double s hc ho] at ht
  exact (alive_iff s hc.2.2.1 hc.2.2.2.2.1).mp ⟨_,orbit_fixed ho,ht⟩

end ReciprocalSums.TraceDivisibility
