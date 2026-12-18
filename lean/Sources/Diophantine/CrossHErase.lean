import DotsCrossKAxes

/-! Delete a single prime from a three-root Euler primitive.  The old level
may or may not already contain the prime.  At a good prime the second
dilation is essential; no hypothesis on the reduction of another model is
used here. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DotsLift.CrossPrime.Triad.Series
open DotsCurve.Center.Receiver.CM.QSeries (Allow)
open scoped Classical
variable {N q : ℕ} {b : ℕ → ℤ}

def mute (b : ℕ → ℤ) (q p : ℕ) : ℤ := if p=q then 0 else b p

def front (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (q : ℕ)
    [Fact q.Prime] : ℤ := if q ∣ N then b q else pointTrace m q

def rear (N q : ℕ) : ℤ := if q ∣ N then 0 else 1

lemma away_factor {p : ℕ} [hq : Fact q.Prime] (hp : p.Prime) (h : p ≠ q) :
    p ∣ N*q ↔ p ∣ N := by
  have hr : ¬p ∣ q := mt (hq.out.dvd_iff_eq hp.ne_one).mp h.symm
  simp [hp.dvd_mul,hr]

lemma mute_allow (hb : Allow N b) (q : ℕ) [Fact q.Prime] :
    Allow (N*q) (mute b q) := by
  intro p hp hd
  by_cases he : p = q
  · simp only [mute, if_pos he,abs_zero]
    exact sq_nonneg _
  rw [mute,if_neg he]
  exact hb p hp ((away_factor hp he).mp hd)

lemma mute_a (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (q : ℕ)
    [Fact q.Prime] (n : ℕ) :
    a m (N*q) (mute b q) n = if q∣n then 0 else a m N b n := by
  by_cases hd : q ∣ n
  · rw [if_pos hd]
    obtain ⟨j,rfl⟩ := hd
    rw [a_bad (show q ∣ N*q from dvd_mul_left _ _)]
    simp [mute]
  rw [if_neg hd]
  have hn : n ≠ 0 := by intro h; apply hd; rw [h]; exact dvd_zero _
  simp only [a,if_neg hn]
  refine Finset.prod_congr rfl ?_
  intro p hp
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  have he : p ≠ q := by rintro rfl; exact hd hpn
  simp only [factor,away_factor hpr he,mute,if_neg he]

lemma all_step (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (q : ℕ)
    [Fact q.Prime] (n : ℕ) :
    (q:ℂ)*coeff m N b (q*n) + (rear N q:ℂ)*(if q∣n then coeff m N b (n/q) else 0)
      = (front m N b q:ℂ)*coeff m N b n := by
  by_cases h : q ∣ N
  · by_cases hn : n=0
    · subst n; simp [coeff]
    have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
    simp only [front,rear,if_pos h, Int.cast_zero,zero_mul,add_zero,coeff,
      a_bad h,Nat.cast_mul,Int.cast_mul]
    field_simp
  simpa [rear,front,h] using primitive_relation m b h n

lemma mute_disk (m : WeierstrassCurve ℚ) (hb : Allow N b) (q : ℕ) [Fact q.Prime]
    {t : ℂ} (ht : ‖t‖<1) :
    (q:ℂ)*eichlerDisk m (N*q) (mute b q) t =
    (q:ℂ)*eichlerDisk m N b t - (front m N b q:ℂ)*eichlerDisk m N b (t^q) +
      (rear N q:ℂ)*eichlerDisk m N b ((t^q)^q) := by
  have hp := (Fact.out : q.Prime).pos
  have hj : Function.Injective (fun n : ℕ => q*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  have hc (n : ℕ) (hn : n∉Set.range (fun i : ℕ => q*i)) : ¬ q ∣ n :=
    fun h => let ⟨j,hj⟩ := h; hn ⟨j,hj.symm⟩
  have hl {u : ℂ} (hu : ‖u‖<1) : ‖u^q‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hp.ne'
  have ha : HasSum (fun n : ℕ => (if q∣n then coeff m N b (n/q) else 0)*(t^q)^n)
      (eichlerDisk m N b ((t^q)^q)) := by
    refine (hj.hasSum_iff (fun n hn => ?_)).mp ?_
    · rw [if_neg (hc n hn),zero_mul]
    refine (absolutely m hb (hl (hl ht))).hasSum.congr_fun (fun n => ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp,
      pow_mul (t^q) q n]
  let f := fun n : ℕ => (q:ℂ)*(coeff m N b n*t^n) -
    (q:ℂ)*(coeff m (N*q) (mute b q) n*t^n)
  have hf : HasSum f ((q:ℂ)*eichlerDisk m N b t -
      (q:ℂ)*eichlerDisk m (N*q) (mute b q) t) :=
    ((absolutely m hb ht).hasSum.mul_left (q:ℂ)).sub
      ((absolutely m (mute_allow hb q) ht).hasSum.mul_left (q:ℂ))
  have hd : HasSum (fun n : ℕ => (q:ℂ)*coeff m N b (q*n) * (t^q)^n)
      ((q:ℂ)*eichlerDisk m N b t - (q:ℂ)*eichlerDisk m (N*q) (mute b q) t) := by
    refine ((hj.hasSum_iff (f:=f) ?_).mpr hf).congr_fun ?_
    · intro n hn; simp only [f,coeff,mute_a,if_neg (hc n hn),sub_self]
    intro n
    simp only [Function.comp_apply,f,coeff,mute_a,dvd_mul_right,ite_true,
      Int.cast_zero,zero_div,zero_mul,mul_zero,sub_zero,pow_mul,mul_assoc]
  have hf' : HasSum (fun n : ℕ => (q:ℂ)*coeff m N b (q*n) * (t^q)^n)
      ((front m N b q:ℂ)*eichlerDisk m N b (t^q) -
        (rear N q:ℂ)*eichlerDisk m N b ((t^q)^q)) := by
    refine (((absolutely m hb (hl ht)).hasSum.mul_left (front m N b q:ℂ)).sub
      (ha.mul_left (rear N q:ℂ))).congr_fun ?_
    intro n
    simp only [←mul_assoc,←all_step m N b q]
    ring
  have hh := hd.unique hf'
  linear_combination -hh

end DotsLift.CrossPrime.Triad.Series
#print axioms DotsLift.CrossPrime.Triad.Series.mute_a
#print axioms DotsLift.CrossPrime.Triad.Series.all_step
#print axioms DotsLift.CrossPrime.Triad.Series.mute_disk
