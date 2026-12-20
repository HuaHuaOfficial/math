import ReciprocalSums.NumberFields.Lower
import ReciprocalSums.Arithmetic.Moments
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

/-! Precise residue classes for the *logarithmic* prime-ideal estimate.
    Reuse the original CRT coordinate and good-prime event; do not use
    unweighted lattice equidistribution in place of prime equidistribution. -/
open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
local instance kaiFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def pos (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (d : Fin 4 → ℕ) (A : ℕ)
    (x : Ideal (𝓞 E) × 𝓞 E) : ℕ × ℕ :=
  (A * valAt e r d x.2 0, valAt e r d x.2 1)

theorem Chart.pos_eq (h : Chart K L A B C a b t η H e c S r d)
    (hl : RawLocal K N L A B C a b)
    (x : Ideal (𝓞 E) × 𝓞 E) (hx : x.2 ∈ S) (he : gen x.2 = c*x.1) :
    pos e r d A x ∈ ReciprocalSums.Count.box L a b t η H ∧
    normQ K C (pos e r d A x) = Ideal.absNorm x.1 ∧
    valAt e r d x.2 = linearQ K A B (pos e r d A x) := by
  obtain ⟨⟨j,k⟩,hw,hn,hr⟩ := h.read x.2 hx x.1 he
  have heq : valAt e r d x.2 = linearQ K A B (j,k) := by
    funext i
    rw [valAt,hr i,Int.toNat_natCast,Nat.mul_div_cancel_left _ (h.dpos i)]
  obtain ⟨hj,hk,-⟩ := (ReciprocalSums.Count.mem_box h.Hpos).mp hw
  obtain ⟨m,hm,-⟩ := (hl.data j k hj hk).1
  have hd : A ∣ j := Int.natCast_dvd_natCast.mp ⟨m,hm⟩
  have hz : pos e r d A x = (j,k) := by
    unfold pos
    rw [heq]
    exact Prod.ext (Nat.mul_div_cancel' hd) rfl
  rw [hz]
  exact ⟨hw,hn,heq⟩

theorem fresh_norm {p : ℕ} {I : Ideal (𝓞 E)}
    (hE : Module.finrank ℚ E = 2) (hI : Prime I) (hp : p.Prime)
    (hsmall : p^2 < Ideal.absNorm I) : ¬p ∣ Ideal.absNorm I := by
  intro hd
  rcases prime_norm_or_scalar hE I hI with hh|⟨q,hq,-,he⟩
  · have h : p = Ideal.absNorm I := ((Nat.dvd_prime hh).mp hd).resolve_left hp.ne_one
    exact (not_le.mpr hsmall) (h ▸ Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · rw [he] at hsmall hd
    have h : p = q := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    exact (ne_of_lt hsmall) (congrArg (· ^ 2) h)

theorem event_by_fibres {ι U : Type*} [DecidableEq U]
    (Ω : Finset ι) (A₀ : Finset U) (f : ι → U)
    (w : ι → ℝ) (pr : ι → Prop) [DecidablePred pr] (h : ∀ x ∈ Ω, pr x ↔ f x ∈ A₀) :
    (∑ x ∈ Ω.filter pr, w x) =
    ∑ y ∈ A₀, ∑ x ∈ Ω.filter (fun x => f x = y), w x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s:=A₀)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_filter]
  by_cases hm : f x ∈ A₀
  · rw [ite_eq_left ((h x hx).mpr hm)]
    have he : A₀.filter (fun y => f x = y) = {f x} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨hm,rfl⟩
    rw [he,Finset.sum_singleton]
  · rw [ite_eq_right ((h x hx).not.mpr hm)]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact (hm (hy'.2.symm ▸ hy'.1)).elim

theorem summed_residual {ι : Type*} (U : Finset ι) (w : ι → ℝ)
    (V N₀ ψ : ℝ) (h : ∀ i ∈ U, |w i - V / N₀| ≤ ψ) :
    |(∑ i ∈ U, w i) - V * (U.card / N₀)| ≤ U.card * ψ := by
  have hconst : V * (U.card / N₀) = ∑ _ ∈ U, V / N₀ := by
    rw [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hconst,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

def index (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (i : T) : Nat.Primes :=
  ⟨i.val,hp i.val i.property⟩

theorem index_inj (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    Function.Injective (index T hp) := by
  intro i j h
  exact Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)

theorem line_eq (p : ℕ) [hp : Fact p.Prime] :
    lineDensity K p Finset.univ = ReciprocalSums.Arithmetic.Local.density K p := by
  unfold lineDensity ReciprocalSums.Arithmetic.Local.density
  rw [dite_eq_left hp.out]
  simp only [Int.cast_natCast]

/-- One genuine logarithmic prime-ideal estimate per residue of a
    squarefree modulus. The sum is over pairs, not principal ideal labels. -/
def CellEstimate (K A : ℕ) (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane)
    (d : Fin 4 → ℕ) (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)) (V ψ : ℝ)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) : Prop :=
  let p := index T hp
  let hi := index_inj T hp
  ∀ y ∈ mainSet p hi K (fun _ => Finset.univ),
    |(∑ x ∈ Ω.filter (fun x => red (modulus p) (pos e r d A x) = y), lnWt x) -
      V / (unitSet p hi K).card| ≤ ψ

theorem logarithmic_residual {ψ : ℝ}
    (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hchart : Chart K L A B C a b t η H e c S r d)
    (hΩ : ∀ x ∈ Ω, x.2 ∈ S ∧ gen x.2 = c*x.1 ∧ Prime x.1 ∧ X ≤ Ideal.absNorm x.1)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (hd : ∀ p ∈ T, ¬p∣N)
    (hsmall : ∀ p ∈ T, p^2 < X) (hψ : 0 ≤ ψ)
    (h : CellEstimate K A e r d Ω V ψ T hp) :
    |subsetMoment Ω lnWt (hit e r d) T - V*(∏ p ∈ T,ReciprocalSums.Arithmetic.Local.density K p)| ≤
      ((∏ p ∈ T,p):ℝ)^2 * ψ := by
  let p := index T hp
  let hi := index_inj T hp
  let U := mainSet p hi K (fun _ => Finset.univ)
  let f (x : Ideal (𝓞 E) × 𝓞 E) := red (modulus p) (pos e r d A x)
  have htest (x : Ideal (𝓞 E) × 𝓞 E) (hx : x ∈ Ω) :
      (∀ q ∈ T, hit e r d q x) ↔ f x ∈ U := by
    obtain ⟨hh,hgen,hpr,hbig⟩ := hΩ x hx
    obtain ⟨hz,hn,he⟩ := hchart.pos_eq hl x hh hgen
    have heq := main_actual p hi hl ht hchart.Hpos
      (x := (pos e r d A x).1) (y := (pos e r d A x).2) hz
      (fun i => hd i.val i.property) (fun _ => Finset.univ)
    refine Iff.trans ?_ heq.symm
    constructor
    · intro hall i
      constructor
      · rw [Prod.mk.eta,hn]
        exact fresh_norm hE hpr (p i).property ((hsmall i.val i.property).trans_le hbig)
      obtain ⟨j,hj⟩ := hall i.val i.property
      rw [he] at hj
      exact ⟨j,Finset.mem_univ j,hj⟩
    · intro hh q hq
      obtain ⟨j,-,hj⟩ := (hh ⟨q,hq⟩).2
      exact ⟨j,he.symm ▸ hj⟩
  have hc : (U.card : ℝ) / (unitSet p hi K).card = ∏ q ∈ T, ReciprocalSums.Arithmetic.Local.density K q := by
    rw [main_count p hi K (fun _ => Finset.univ)]
    have hden (i : T) : lineDensity K (p i).val Finset.univ =
        ReciprocalSums.Arithmetic.Local.density K i.val := line_eq _
    simp_rw [hden]
    exact Finset.prod_coe_sort T (fun q => ReciprocalSums.Arithmetic.Local.density K q)
  have hm : (modulus p : ℝ) = ∏ q ∈ T,(q:ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Finset.prod_coe_sort T id)
  have hU : (U.card : ℝ) ≤ (∏ q ∈ T,(q:ℝ))^2 := by
    rw [← hm]
    have hcard : U.card ≤ modulus p ^2 := by
      simpa only [Fintype.card_prod,ZMod.card,pow_two] using Finset.card_le_univ U
    exact_mod_cast hcard
  unfold subsetMoment
  rw [event_by_fibres Ω U f lnWt (fun x => ∀ q ∈ T, hit e r d q x) htest,← hc]
  exact (summed_residual U (fun y => ∑ x ∈ Ω.filter (fun x => f x = y), lnWt x)
    V _ ψ h).trans (mul_le_mul_of_nonneg_right hU hψ)

/-- Aggregate cost paid for *all* d through the sieve exponent, including d=1. -/
theorem log_cost (M : ℕ) (ψ : ℝ) (hψ : 0 ≤ ψ) :
    (∑ j ∈ Finset.Icc 1 M, (j:ℝ)^2 * ψ) ≤ (M:ℝ)^3 * ψ := by
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 M, (M:ℝ)^2 * ψ := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ?_ 2) hψ
      exact_mod_cast (Finset.mem_Icc.mp hj).2
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      ring


/-- All true common data apart from the four *single variable* tests.
    The new cap is per CRT class even for T empty, with a single ψ
    independent of residue and squarefree modulus. -/
structure ClassControl (K N A : ℕ) (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane)
    (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (X : ℕ) (Q R : Finset ℕ) (ρ V w ψ : ℝ)
    (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)) : Prop where
  region : ∀ x ∈ Ω, x.2 ∈ S ∧ gen x.2 = c*x.1 ∧ Prime x.1
  gate : ∀ x ∈ Ω, ∀ i, g i (entries e r x.2 i)
  units : ∀ x ∈ Ω, ∀ p ∈ R, p ∉ Q → ¬hit e r d p x
  sieving : ∀ p ∈ Q, ReciprocalSums.Arithmetic.Local.good K p ∧ (p : ℝ) ≤ w ∧ ¬p∣N
  subset : Q ⊆ R
  primes : ∀ p ∈ R, p.Prime
  width : 2 ≤ w
  narrow : w^2 < (X:ℝ)
  base : 0 ≤ V
  scale : 0 < ρ
  scaleBound : normalizer R ≤ ρ
  nonneg : 0 ≤ ψ
  uniform : (⌊w^sieveExponent⌋₊:ℝ)^3 * ψ * ρ ^ 4 ≤ V / 18
  cells : ∀ T : Finset ℕ, ∀ hT : T ⊆ Q, (∏ p ∈ T,p) ≤ ⌊w^sieveExponent⌋₊ →
    CellEstimate K A e r d Ω V ψ T (fun p hp => (sieving p (hT hp)).1.1)

theorem ClassControl.input {ψ : ℝ}
    (h : ClassControl K N A e r d g c S X Q R ρ V w ψ Ω)
    (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hchart : Chart K L A B C a b t η H e c S r d)
    (hc : c ≠ 0) (hf : FourControl e c S r u v D X q P) :
    PrimeInput K e r d g c S (normCut e X) Q R ρ V w
      (fun m => (m:ℝ)^2 * ψ) Ω := by
  have hΩ (x) (hx : x ∈ Ω) : x.2 ∈ S ∧ gen x.2 = c*x.1 ∧ Prime x.1 ∧ X ≤ Ideal.absNorm x.1 :=
    let h0 := h.region x hx
    ⟨h0.1,h0.2.1,h0.2.2,hf.largeIdeal hc _ h0.1 _ h0.2.1⟩
  refine ⟨?_,h.gate,h.units,(fun p hp => ⟨(h.sieving p hp).1,(h.sieving p hp).2.1⟩),
    h.subset,h.primes,h.width,h.base,h.scale,h.scaleBound,
    fun m _ => mul_nonneg (sq_nonneg _) h.nonneg,
    (mul_le_mul_of_nonneg_right (log_cost _ _ h.nonneg) (by positivity)).trans h.uniform,?_⟩
  · intro x hx
    obtain ⟨hs,hgen,hpr,-⟩ := hΩ x hx
    refine ⟨ReciprocalSums.Buchstab.mem_box.mpr ⟨hpr.ne_zero,?_⟩,hs,hgen,hpr⟩
    have he := normCut_mem e (hf.heightS _ hs)
    rw [hgen,map_mul] at he
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
      (fun hz => hc (Ideal.absNorm_eq_zero_iff.mp hz)))).trans he
  · intro T hT hbound
    have hs (p) (hp : p ∈ T) : p^2 < X := by
      have H := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ p) (h.sieving p (hT hp)).2.1 2
      exact_mod_cast H.trans_lt h.narrow
    have he := logarithmic_residual hE hl ht hchart hΩ T _
      (fun p hp => (h.sieving p (hT hp)).2.2) hs h.nonneg (h.cells T hT hbound)
    simpa only [Nat.cast_prod] using he

end ReciprocalSums.PrimesInNumberFields
