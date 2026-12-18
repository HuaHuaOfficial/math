import Mathlib

namespace DotsFiveTerm

/-- The same discriminant used in the real quadratic norm in theorem P. -/
theorem norm_discriminant (K : ℤ) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    0 < (K - 9) * (K - 25) ∧ ¬ ∃ m : ℤ, m ^ 2 = (K - 9) * (K - 25) := by
  constructor
  · exact mul_pos (by omega) (by omega)
  · rintro ⟨m, hm⟩
    let X := K - 17
    let M := |m|
    have hX : 15 ≤ X := by dsimp [X]; omega
    have hM : 0 ≤ M := abs_nonneg m
    have hdiff : X ^ 2 - M ^ 2 = 64 := by
      dsimp [X, M]
      rw [sq_abs]
      nlinarith [hm]
    have hMX : M < X := by
      by_contra! hv
      have hbad : 0 ≤ (M - X) * (M + X) :=
        mul_nonneg (sub_nonneg.mpr hv) (by omega)
      nlinarith [hbad, hdiff]
    let a := X - M
    let b := X + M
    have ha : 0 < a := by dsimp [a]; omega
    have hab : a * b = 64 := by dsimp [a, b]; nlinarith [hdiff]
    have hpar : a % 2 = b % 2 := by dsimp [a, b]; omega
    have heven : a % 2 = 0 := by
      have hmul : (a*b) % 2 = 0 := by rw [hab]; decide
      rw [Int.mul_emod, ← hpar] at hmul
      by_contra hh
      have h1 : a % 2 = 1 := by omega
      rw [h1] at hmul
      norm_num at hmul
    have halow : a < 4 := by
      by_contra! hge
      have hb : a ≤ b := by dsimp [a, b]; omega
      have hnon : 0 ≤ (a-4)*(b-4) :=
        mul_nonneg (sub_nonneg.mpr hge) (by omega)
      have habsum : 30 ≤ a+b := by dsimp [a,b]; omega
      nlinarith [hab,hnon,habsum]
    have ha2 : a = 2 := by omega
    rw [ha2] at hab
    have hK' : K = 34 := by dsimp [a, b, X] at ha2 hab; omega
    omega

/-- Rationals whose square is an integer already have denominator one. -/
lemma int_of_rat_sq (r : ℚ) (d : ℤ) (h : r^2 = (d : ℚ)) :
    (r.num : ℚ) = r := by
  have hcop : (r.num.natAbs * r.num.natAbs).Coprime (r.den * r.den) := by
    exact (r.reduced.mul_left r.reduced).mul_right (r.reduced.mul_left r.reduced)
  have hd : (r*r).den = 1 := by
    rw [← pow_two, h]
    simp
  rw [Rat.mul_den, Int.natAbs_mul, hcop.gcd_eq_one, Nat.div_one] at hd
  apply (Rat.den_eq_one_iff r).mp
  have hp : 0 < r.den := r.pos
  nlinarith

theorem norm_discriminant_rat (K : ℤ) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    ¬ IsSquare (((K - 9) * (K - 25) : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have hk : r^2 = (((K-9)*(K-25) : ℤ) : ℚ) := by rw [pow_two]; exact hr.symm
  have huse := int_of_rat_sq r ((K-9)*(K-25)) hk
  apply (norm_discriminant K hK h4).2
  refine ⟨r.num, ?_⟩
  exact_mod_cast (show ((r.num : ℚ)^2) = (((K-9)*(K-25) : ℤ) : ℚ) by rw [huse]; exact hk)

def coneF (K t : ℚ) : ℚ := -t^2 + (K-15)*t - K

/-- An admissible rational slope with any specified positive rational margin.
    This does not assert any prime values. -/
theorem exists_slope_small_positive (K eps : ℚ) (hK : 32 ≤ K) (heps : 0 < eps) :
    ∃ t : ℚ, 14 < t ∧ t < K ∧ 0 < coneF K t ∧
      coneF K t < eps * ((t-1)*(K-t)) := by
  let k : ℝ := K
  let e : ℝ := eps
  have hk : 32 ≤ k := by
    change (32 : ℝ) ≤ (K : ℝ)
    exact_mod_cast hK
  have he : 0 < e := by
    change (0 : ℝ) < (eps : ℝ)
    exact_mod_cast heps
  let D : ℝ := (k-9)*(k-25)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  let s := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.2 hD
  have hs2 : s^2 = D := Real.sq_sqrt (le_of_lt hD)
  let u := (k-15+s)/2
  let l := (k-15-s)/2
  have hlu : l < u := by dsimp [l,u]; linarith
  have hfactor (t : ℝ) : (u-t)*(t-l) = -t^2+(k-15)*t-k := by
    dsimp [u,l,D] at *
    nlinarith [hs2]
  have h14 : l < 14 ∧ 14 < u := by
    have hfp : 0 < (u-14)*(14-l) := by rw [hfactor]; linarith
    rcases mul_pos_iff.mp hfp with hp | hn
    · constructor <;> linarith [hp.1,hp.2]
    · exfalso
      linarith [hn.1,hn.2]
  have huk : u < k := by
    by_contra! hh
    have hsk : k+15 ≤ s := by dsimp [u] at hh; linarith
    have hn : 0 ≤ (s-(k+15))*(s+k+15) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [D] at hs2
    nlinarith [hn,hs2]
  let A : ℝ := 13 * (k-u)
  have hA : 0 < A := by dsimp [A]; linarith
  let d : ℝ := min (u-14) (e*A/(u-l))
  have hd : 0 < d := lt_min (by linarith [h14.2])
    (div_pos (mul_pos he hA) (sub_pos.mpr hlu))
  obtain ⟨t, ht₀, ht₁⟩ := exists_rat_btwn (show u-d < u by linarith)
  have ht14 : (14:ℝ) < t := by
    have hb : d ≤ u-14 := min_le_left .. 
    linarith
  have htk : (t:ℝ) < k := lt_trans ht₁ huk
  have htl : l < (t:ℝ) := by linarith [h14.1,ht14]
  have htpos : 0 < (u-(t:ℝ))*((t:ℝ)-l) :=
    mul_pos (by linarith) (by linarith)
  have hprod : (u-(t:ℝ))*((t:ℝ)-l) < e*A := by
    have hb : d ≤ e*A/(u-l) := min_le_right ..
    have hp : (u-(t:ℝ))*(u-l) < e*A :=
      (lt_div_iff₀ (sub_pos.mpr hlu)).mp (by linarith)
    exact lt_trans (mul_lt_mul_of_pos_left (by linarith) (by linarith)) hp
  have hAden : A < ((t:ℝ)-1)*(k-(t:ℝ)) := by
    calc
      A < ((t:ℝ)-1)*(k-u) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hb : (u-(t:ℝ))*((t:ℝ)-l) < e * (((t:ℝ)-1)*(k-(t:ℝ))) :=
    lt_trans hprod (mul_lt_mul_of_pos_left hAden he)
  rw [hfactor] at htpos hb
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast ht14
  · dsimp [k] at htk
    exact_mod_cast htk
  · unfold coneF
    dsimp [k] at htpos
    exact_mod_cast htpos
  · unfold coneF
    dsimp [k,e] at hb
    exact_mod_cast hb

/-- The real-geometry side of the negative-point input, over rational slopes. -/
theorem exists_slope_mu (K eps : ℚ) (hK : 32 ≤ K) (heps : 0 < eps) :
    ∃ t μ : ℚ, 14 < t ∧ t < K ∧ 0 < μ ∧ μ < eps ∧
      (1-μ)*(t-1)*(K-t) = 16*t := by
  obtain ⟨t,ht₁,ht₂,hF,hFe⟩ := exists_slope_small_positive K eps hK heps
  have hd : 0 < (t-1)*(K-t) := mul_pos (by linarith) (sub_pos.mpr ht₂)
  refine ⟨t, coneF K t / ((t-1)*(K-t)), ht₁, ht₂,
    div_pos hF hd, (div_lt_iff₀ hd).2 hFe, ?_⟩
  have heq : (coneF K t / ((t-1)*(K-t))) * ((t-1)*(K-t)) = coneF K t :=
    div_mul_cancel₀ _ (ne_of_gt hd)
  unfold coneF at heq ⊢
  nlinarith [heq]

/-- The size-\(H\) selection lemma may be fed a strict rational rectangle.
    This verifies the real margins of that rectangle, not the selection lemma. -/
theorem exists_strict_prime_rectangle (K eps : ℚ) (hK : 32 ≤ K) (heps : 0 < eps) :
    ∃ t η : ℚ, 0 < η ∧ ∀ x y : ℝ,
      |x-(t:ℝ)| ≤ (η:ℝ) → |y-1| ≤ (η:ℝ) →
      0 < y ∧ 14*y < x ∧ x < (K:ℝ)*y ∧
        0 < -x^2+((K:ℝ)-15)*x*y-(K:ℝ)*y^2 ∧
        -x^2+((K:ℝ)-15)*x*y-(K:ℝ)*y^2 <
          (eps:ℝ)*(x-y)*((K:ℝ)*y-x) := by
  obtain ⟨t,ht₁,ht₂,hf,hm⟩ := exists_slope_small_positive K eps hK heps
  let F (p : ℝ × ℝ) : ℝ := -p.1^2+((K:ℝ)-15)*p.1*p.2-(K:ℝ)*p.2^2
  let M (p : ℝ × ℝ) : ℝ := (eps:ℝ)*(p.1-p.2)*((K:ℝ)*p.2-p.1)
  let p₀ : ℝ × ℝ := ((t:ℝ),1)
  have fc : Continuous F := by dsimp [F]; fun_prop
  have mc : Continuous M := by dsimp [M]; fun_prop
  have hy : p₀ ∈ {p : ℝ × ℝ | 0 < p.2} := by simp [p₀]
  have hx₁ : p₀ ∈ {p : ℝ × ℝ | 14*p.2 < p.1} := by
    simpa [p₀] using (show (14:ℝ) < (t:ℝ) by exact_mod_cast ht₁)
  have hx₂ : p₀ ∈ {p : ℝ × ℝ | p.1 < (K:ℝ)*p.2} := by
    simpa [p₀] using (show (t:ℝ) < (K:ℝ) by exact_mod_cast ht₂)
  have hF : p₀ ∈ {p : ℝ × ℝ | 0 < F p} := by
    have hp : 0 < -((t:ℝ)^2)+((K:ℝ)-15)*(t:ℝ)-(K:ℝ) := by
      unfold coneF at hf
      exact_mod_cast hf
    simpa [F,p₀] using hp
  have hM : p₀ ∈ {p : ℝ × ℝ | F p < M p} := by
    have hp : -((t:ℝ)^2)+((K:ℝ)-15)*(t:ℝ)-(K:ℝ) <
        (eps:ℝ)*(((t:ℝ)-1)*((K:ℝ)-(t:ℝ))) := by
      unfold coneF at hm
      exact_mod_cast hm
    simpa [M,F,p₀,mul_assoc] using hp
  have hy' := (isOpen_lt (continuous_const : Continuous (fun _ : ℝ×ℝ => (0:ℝ)))
    continuous_snd).mem_nhds hy
  have hx₁' := (isOpen_lt
    (show Continuous (fun p : ℝ×ℝ => 14*p.2) by fun_prop) continuous_fst).mem_nhds hx₁
  have hx₂' := (isOpen_lt continuous_fst
    (show Continuous (fun p : ℝ×ℝ => (K:ℝ)*p.2) by fun_prop)).mem_nhds hx₂
  have hF' := (isOpen_lt continuous_const fc).mem_nhds hF
  have hM' := (isOpen_lt fc mc).mem_nhds hM
  have nhy : ∀ᶠ p in nhds p₀, 0 < p.2 := hy'
  have nhx₁ : ∀ᶠ p in nhds p₀, 14*p.2 < p.1 := hx₁'
  have nhx₂ : ∀ᶠ p in nhds p₀, p.1 < (K:ℝ)*p.2 := hx₂'
  have nhF : ∀ᶠ p in nhds p₀, 0 < F p := hF'
  have nhM : ∀ᶠ p in nhds p₀, F p < M p := hM'
  obtain ⟨r,hr,hrgood⟩ := Metric.eventually_nhds_iff.mp
    (nhy.and (nhx₁.and (nhx₂.and (nhF.and nhM))))
  obtain ⟨η,hη₀,hηr⟩ := exists_rat_btwn hr
  refine ⟨t,η,by exact_mod_cast hη₀, ?_⟩
  intro x y hx hy
  have hd : dist (x,y) p₀ < r := by
    dsimp [p₀]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_le_of_lt hx hηr) (lt_of_le_of_lt hy hηr)
  simpa [F,M] using (hrgood (y := (x,y)) hd)

end DotsFiveTerm
#print axioms DotsFiveTerm.exists_strict_prime_rectangle
#print axioms DotsFiveTerm.exists_slope_mu
#print axioms DotsFiveTerm.norm_discriminant
#print axioms DotsFiveTerm.norm_discriminant_rat
#print axioms DotsFiveTerm.exists_slope_small_positive
