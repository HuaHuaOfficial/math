import ReciprocalSums.NumberFields.Cell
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

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

def sift (N z : ℕ) := z.primesLE.filter fun p => 19 ≤ p ∧ ¬p∣N

theorem mother_unit (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (ho : 0 < orient e β) (hβ : rootEq K β) (hh : 0 < H)
    (hs : Seed K N L C a b x₀ y₀) {w : Ideal (𝓞 E) × 𝓞 E}
    (hw : w ∈ mother (region β L C a b t η H) (anchor β a b C)
        M (fixedMod L C e β) (lift β (x₀,y₀)))
    (hp : p ∈ z.primesLE) (hp' : p ∉ sift N z) :
    ¬hit e (rows K e β) (denoms A B e β) p w := by
  obtain ⟨⟨-,hα⟩,-,hgen,hseed⟩ := mother_mem.mp hw
  obtain ⟨hz,-,hv⟩ := (actual_chart hE hl hβ ho ht hh).pos_eq hl w hα hgen
  have hprime := (Nat.mem_primesLE.mp hp).2
  rintro ⟨i,hi⟩
  rw [hv] at hi
  let u := pos e (rows K e β) (denoms A B e β) A w
  by_cases hn : p∣N
  · exact (old_unit hl ht hh (x:=u.1) (y:=u.2) hz hprime hn).1 ⟨i,hi⟩
  have ht' : p<19 := not_le.mp (fun h =>
    hp' (mem_filter.mpr ⟨hp,h,hn⟩))
  have hd : p∣L*C*Nat.factorial 18 := dvd_mul_of_dvd_right
    (hprime.dvd_factorial.mpr (by omega)) _
  rw [← pos_lift hl ht ho hh w hα] at hseed
  have hred := fixed_red (x:=u.1) (y:=u.2) ho hseed hd
  let _ : Fact p.Prime := ⟨hprime⟩
  have hbad := (local_events hl ht hh (x:=u.1) (y:=u.2) hz hn univ).2.mpr
    (Or.inr ⟨i,mem_univ _,hi⟩)
  rw [hred] at hbad
  exact hs.2.2 p hprime ht' hn hbad

theorem weight_budget {x y L V : ℝ} (j : ℕ) (hV : 0 < V) (_hx : 0 ≤ x)
    (hy : 0 ≤ y) (hL : 0 < L) (ha : y ≤ L ^ j) (hb : 18/V ≤ L) :
    y^3 * (x^2 / L^(j*3+9)) * (L^2)^4 ≤ V*x^2/18 := by
  have hh : 18 ≤ L*V := (div_le_iff₀ hV).mp hb
  calc
    _ ≤ (L^j)^3 * (x^2 / L^(j*3+9)) * (L^2)^4 := by gcongr
    _ = x^2/L := by rw [pow_add,pow_mul]; field_simp
    _ ≤ V*x^2/18 := by
      rw [div_le_div_iff₀ hL (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]

def logDegree (P : ℕ) := (budget P+2)*sieveExponent

theorem budget_scale (P : ℕ) (hV : 0 < V) : ∀ᶠ X : ℕ in atTop,
    let w := (smallCut P X:ℝ)
    2 ≤ w ∧ w^2 < X ∧ 0 < scale X ∧
    normalizer (smallCut P X).primesLE ≤ scale X ∧
    (⌊w^sieveExponent⌋₊:ℝ) ≤ (Real.log X)^(logDegree P) ∧
    (⌊w^sieveExponent⌋₊:ℝ)^3 * ((X:ℝ)^2 / Real.log X ^ (logDegree P*3+9)) *
      scale X ^ 4 ≤ V*(X:ℝ)^2/18 := by
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2,
    ReciprocalSums.MeanValues.Lattice.log_eventually (18/V),ReciprocalSums.Diophantine.PrimeProfile.small_normalizer (budget P+2),
    ReciprocalSums.MeanValues.Lattice.log_power_small 2 ((budget P+2)*2)] with X h2 hv hn hpow
  have hL : 0 < Real.log X := by linarith
  let U := budget P+2
  have hL' : 2 ≤ (Real.log X)^U := h2.trans (le_self_pow₀ (by linarith : 1 ≤ Real.log X)
      (show U ≠ 0 by unfold U; omega))
  have hu : (smallCut P X:ℝ) ≤ (Real.log X)^U := Nat.floor_le (show 0 ≤ (Real.log X)^U by linarith)
  have hw : (⌊(smallCut P X:ℝ)^sieveExponent⌋₊:ℝ) ≤ (Real.log X)^(logDegree P) := by
    rw [logDegree,pow_mul]
    exact (Nat.floor_le (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) hu _)
  refine ⟨?_,?_,show 0<(Real.log X)^2 by positivity,?_,hw,
    weight_budget _ hV (by positivity) (by positivity) hL hw hv⟩
  · exact_mod_cast (show 2 ≤ smallCut P X from Nat.le_floor (by simpa using hL'))
  · rw [pow_mul] at hpow
    exact (pow_le_pow_left₀ (by positivity) hu 2).trans_lt
      ((show ((Real.log X)^U)^2 < 2*((Real.log X)^U)^2 by
        have : 0 < ((Real.log X)^U)^2 := by positivity
        linarith).trans_le hpow)
  · exact hn.trans (by unfold scale; nlinarith)

end ReciprocalSums.PrimesInNumberFields
