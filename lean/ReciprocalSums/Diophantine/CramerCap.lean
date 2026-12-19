import ReciprocalSums.GowersNorms.Physical

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open scoped Topology
open ReciprocalSums.CramerModel

/-- Elementary subcritical pressure bound; only the residue of the zeta function
at one enters, not a prime uniformity theorem. -/
def pressure (X : ℕ) := 1+1/(2*Real.log X)

def zetaWeight (s : ℝ) : ℕ →* ℝ :=
  { toFun := fun n => 1/(n:ℝ)^s
    map_one' := by simp
    map_mul' := by
      intro m n
      simp only [Nat.cast_mul,Real.mul_rpow (by positivity : 0 ≤ (m:ℝ))
        (by positivity : 0 ≤ (n:ℝ)),one_div,mul_inv] }

theorem pressure_limit : Tendsto pressure atTop (𝓝[>] 1) := by
  have hx : Tendsto (fun X : ℕ => 2*Real.log X) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun X : ℕ => 1+1/(2*Real.log X)) atTop (𝓝 1)
    simpa only [add_zero] using
      ((tendsto_const_nhds (x:=(1:ℝ))).add (hx.const_div_atTop 1))
  · filter_upwards [hx.eventually (eventually_gt_atTop 0)] with X hX
    exact show (1:ℝ) < 1+1/(2*Real.log X) from lt_add_of_pos_right _ (one_div_pos.mpr hX)

theorem pressure_estimate :
    ∀ᶠ X : ℕ in atTop, ∑' n, zetaWeight (pressure X) n ≤ 4*Real.log X := by
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp pressure_limit).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  filter_upwards [h,Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually
    (eventually_gt_atTop 0)] with X hv hl
  change 0 < Real.log X at hl
  change (pressure X-1)*(∑' n : ℕ, 1/(n:ℝ)^pressure X) < 2 at hv
  rw [show pressure X-1 = 1/(2*Real.log X) by unfold pressure;ring,
    one_div,inv_mul_lt_iff₀ (by positivity)] at hv
  change (∑' n : ℕ, 1/(n:ℝ)^pressure X) ≤ 4*Real.log X
  linarith

theorem pressure_cover {X p : ℕ} (hp : p.Prime) (hx : p ≤ X) :
    1/(2*(p:ℝ)) ≤ zetaWeight (pressure X) p ∧ zetaWeight (pressure X) p < 1 := by
  have hpp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1:ℝ) < p := by linarith
  have hm : (p:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_pos (hp1.trans_le hm)
  have hs : 1 < pressure X := by unfold pressure;exact lt_add_of_pos_right _ (by positivity)
  have hpx : (p:ℝ)^pressure X ≤ 2*(p:ℝ) := by
    rw [pressure,Real.rpow_add (by linarith : (0:ℝ)<p),Real.rpow_one,
        Real.rpow_def_of_pos (by linarith : (0:ℝ)<p),mul_comm 2 (p:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_one]
    have h1 := Real.log_le_log (by linarith : (0:ℝ) < p) hm
    nlinarith [Real.log_two_gt_d9]
  change 1/(2*(p:ℝ)) ≤ 1/(p:ℝ)^pressure X ∧ 1/(p:ℝ)^pressure X < 1
  have hlo : (1:ℝ) < (p:ℝ)^pressure X := Real.one_lt_rpow hp1 (by linarith)
  exact ⟨one_div_le_one_div_of_le (by linarith) hpx,(div_lt_one (by linarith)).mpr hlo⟩

theorem pressure_majorizes {X p : ℕ} (hp : p.Prime) (hx : p ≤ X) :
    ReciprocalSums.Arithmetic.Local.normalizer p ≤ ((1 - zetaWeight (pressure X) p)⁻¹)^3 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  obtain ⟨hy,hz⟩ := pressure_cover hp hx
  have hn := sub_pos.mpr hz
  have hp1 : (0:ℝ) < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  rw [normalizer_eq hp.pos,inv_pow,inv_le_inv₀ hp1 (by positivity)]
  calc
    _ ≤ (1-1/(2*(p:ℝ)))^3 := pow_le_pow_left₀ hn.le (sub_le_sub_left hy _) _
    _ ≤ 1-1/(p:ℝ) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hp0.le]

set_option maxHeartbeats 800000 in
theorem normalizer_cap :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, Q ≤ X →
      (∏ p ∈ Q.primesLE, ReciprocalSums.Arithmetic.Local.normalizer p) ≤ (4*Real.log X)^3 := by
  filter_upwards [pressure_estimate, pressure_limit.eventually eventually_mem_nhdsWithin]
    with X hZ hs
  intro Q hQ
  let f := zetaWeight (pressure X)
  have fs : Summable f := Real.summable_one_div_nat_rpow.mpr (show 1 < pressure X from hs)
  have hpos (n : ℕ) : 0 ≤ f n := by change 0 ≤ 1/(n:ℝ)^pressure X;positivity
  have hs' : (∏ p ∈ Q.primesLE, (1 - f p)⁻¹) =
      ∑' n : (Q+1).smoothNumbers, f n :=
    EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers fs (Q+1)
  calc
    _ ≤ ∏ p ∈ Q.primesLE, ((1 - f p)⁻¹)^3 := by
      apply prod_le_prod₀
      · exact fun _ h => zero_le_one.trans (normalizer_one (Nat.mem_primesLE.mp h).2.two_le)
      · intro p h
        exact pressure_majorizes (Nat.mem_primesLE.mp h).2 ((Nat.mem_primesLE.mp h).1.trans hQ)
    _ = (∑' n : (Q+1).smoothNumbers, f n)^3 := by rw [prod_pow,hs']
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (tsum_nonneg (fun n : (Q+1).smoothNumbers => hpos n))
      ((Summable.tsum_subtype_le f (Q+1).smoothNumbers hpos fs).trans hZ) _

theorem model_cap :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, Q ≤ X → ∀ x : ℤ, |model Q x| ≤ (4*Real.log X)^3 := by
  filter_upwards [normalizer_cap] with X hx
  intro Q hQ x
  unfold model cramer
  rw [abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_).trans (hx Q hQ)
  intro p hp
  have ha := zero_le_one.trans (normalizer_one (Nat.mem_primesLE.mp hp).2.two_le)
  unfold oneFactor
  split
  · rwa [abs_zero]
  · exact (abs_of_nonneg ha).le

end ReciprocalSums.Diophantine.PrimeProfile
