import AstraBoxError

/-! Unweighted finite simultaneous sieve events in the original box.
For the semi event the normalized main coefficient is the product of the
computed finite-field bad densities. For the main event it is conditional
on the norm-unit residue class. No prime-ideal equidistribution is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace G5.AstraMoments
open DotsRaw DotsRectangle G5.AstraCount G5.AstraLattice G5.AstraCRT G5.AstraDensity
open G5.AstraTransference G5.AstraBoxError
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K N L A B C a b : ℕ} {t η : ℚ} {H : ℝ}

local instance primeFact (r : Nat.Primes) : Fact r.val.Prime := ⟨r.property⟩
variable (r : ι → Nat.Primes) (hinj : Function.Injective r)

abbrev modulus := ∏ i,(r i).val

omit [DecidableEq ι] in
theorem good_mod (h : RawLocal K N L A B C a b) (hd : ∀ i, ¬(r i).val∣N) :
    L.Coprime (modulus r) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  exact ((r i).property.coprime_iff_not_dvd.mpr
    (fun e => hd i ((h.primes _ (r i).property).mpr e))).symm

instance mod_nonzero : NeZero (modulus r) := by
  constructor
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (r i).property.ne_zero)

omit [DecidableEq ι] in
theorem normalized (a₀ : ℕ) :
    (a₀:ℝ)*width L (modulus r) η H ^ 2 =
      (a₀:ℝ)/(modulus r:ℝ)^2 * (2*(η:ℝ)*H/L)^2 := by
  unfold width
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem semi_moment (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hd : ∀ i, ¬(r i).val∣N) (s : ι → Finset (Fin 4)) :
    |(((box L a b t η H).filter (fun z => ∀ i,
      (r i).val∣normQ K C z ∨ ∃ j ∈ s i, (r i).val∣linearQ K A B z j)).card:ℝ) -
      (∏ i, semiDensity K (r i).val (s i)) * (2*(η:ℝ)*H/L)^2| ≤
      (semiSet r hinj K s).card*(2*width L (modulus r) η H+1) := by
  have e := box_error (d:=modulus r) (Nat.pos_of_ne_zero h.l0)
    (good_mod r h hd) hr hh a b (semiSet r hinj K s)
  rw [normalized r] at e
  have eq : (box L a b t η H).filter (fun z => ∀ i,
      (r i).val∣normQ K C z ∨ ∃ j ∈ s i, (r i).val∣linearQ K A B z j) =
      (box L a b t η H).filter (fun z=> red (modulus r) z ∈ semiSet r hinj K s) := by
    apply Finset.filter_congr
    rintro ⟨x,y⟩ hz
    exact (semi_actual r hinj h hr hh hz hd s).symm
  rw [eq, ← semi_count r hinj]
  convert e using 1

theorem units_pos (K : ℕ) :
    0 < (unitSet r hinj K).card := by
  unfold unitSet
  rw [card_residues]
  refine Finset.prod_pos ?_
  intro i _
  exact Finset.card_pos.mpr ⟨(1,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp [AstraLocal.Q]⟩⟩

theorem main_moment (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hd : ∀ i, ¬(r i).val∣N) (s : ι → Finset (Fin 4)) :
    |(((box L a b t η H).filter (fun z => ∀ i,
      ¬(r i).val∣normQ K C z ∧ ∃ j ∈ s i, (r i).val∣linearQ K A B z j)).card:ℝ) -
      (∏ i, lineDensity K (r i).val (s i)) *
        ((unitSet r hinj K).card*width L (modulus r) η H ^ 2)| ≤
      (mainSet r hinj K s).card*(2*width L (modulus r) η H+1) := by
  have e := box_error (d:=modulus r) (Nat.pos_of_ne_zero h.l0)
    (good_mod r h hd) hr hh a b (mainSet r hinj K s)
  have eq : (box L a b t η H).filter (fun z => ∀ i,
      ¬(r i).val∣normQ K C z ∧ ∃ j ∈ s i, (r i).val∣linearQ K A B z j) =
      (box L a b t η H).filter (fun z=> red (modulus r) z ∈ mainSet r hinj K s) := by
    apply Finset.filter_congr
    rintro ⟨x,y⟩ hz
    exact (main_actual r hinj h hr hh hz hd s).symm
  have nn : ((unitSet r hinj K).card:ℝ)≠0 := by exact_mod_cast (units_pos r hinj K).ne'
  rw [eq,← main_count r hinj,← mul_assoc,div_mul_cancel₀ _ nn]
  convert e using 1

end G5.AstraMoments
end
#print axioms G5.AstraMoments.good_mod
#print axioms G5.AstraMoments.semi_moment
#print axioms G5.AstraMoments.units_pos
#print axioms G5.AstraMoments.main_moment

