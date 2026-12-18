import DotsExactReflection

/-! For each N ≥ 3, a *single* negative point in the open window
0 < μ < (6K)⁻² suffices, independent of the requested dimension. -/
set_option autoImplicit false
namespace DotsExact
open Reciprocal

def width (K : ℚ) : ℚ := (1/(6*K))^2

def SinglePointInput : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    NegativePoint (4*((N:ℚ)+5)) (width (4*((N:ℚ)+5)))

def corner (d u v : ℚ) : ℚ := (1-d)*(1+u)*(1+v)

lemma in_zone {d u v : ℚ} (hd : 0 < d) (hd' : d < 1/14)
    (hu : |u| ≤ d/6) (hv : |v| ≤ d/6) : Zone d (corner d u v) := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  have hl := mul_le_mul (show 1-d/6 ≤ 1+u by linarith)
    (show 1-d/6 ≤ 1+v by linarith) (by linarith) (by linarith)
  have hr := mul_le_mul (show 1+u ≤ 1+d/6 by linarith)
    (show 1+v ≤ 1+d/6 by linarith) (by linarith) (by linarith)
  have h₁ : 1-d/3 < (1+u)*(1+v) := by linarith [sq_pos_of_pos hd]
  have h₂ : (1+u)*(1+v) ≤ 1+d/2 := by
    linarith [mul_nonneg hd.le (show 0 ≤ 6-d by linarith)]
  have h₃ : (1-d)*(1+d/2) < 1 := by linarith [sq_nonneg d]
  unfold Zone corner
  rw [mul_assoc]
  exact ⟨mul_lt_mul_of_pos_left h₁ (by linarith),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (by linarith)) h₃⟩

lemma corner_sum (d w z : ℚ) (hd : 0 < 1-d) (hw : w^2 < 1) (hz : z^2 < 1) :
    1/corner d w z + 1/corner d w (-z) + 1/corner d (-w) z + 1/corner d (-w) (-z)
      = 4/((1-d)*((1-w^2)*(1-z^2))) := by
  have h₁ : 0 < 1+w := by nlinarith [sq_nonneg (w+1)]
  have h₂ : 0 < 1+ -w := by nlinarith [sq_nonneg (w-1)]
  have h₃ : 0 < 1+z := by nlinarith [sq_nonneg (z+1)]
  have h₄ : 0 < 1+ -z := by nlinarith [sq_nonneg (z-1)]
  unfold corner
  rw [show 1-w^2=(1+w)*(1+ -w) by ring,show 1-z^2=(1+z)*(1+ -z) by ring]
  field_simp
  ring

theorem fixed_seed {N : ℕ}
    (src : NegativePoint (4*((N:ℚ)+5)) (width (4*((N:ℚ)+5)))) :
    ∃ d a b c e : ℚ, Seed N d a b c e := by
  let K := 4*((N:ℚ)+5)
  obtain ⟨t,m,x,y,ht,htK,hm,hme,hF,hx,hxy⟩ := src
  change t < K at htK
  change m < (1/(6*K))^2 at hme
  let d := 1/t
  have ht₀ : 0 < t := by linarith
  have hK : 0 < K := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1/14 := by unfold d; rw [div_lt_div_iff₀ ht₀ (by norm_num)]; linarith
  have hlow : 0 < 1-d := by linarith
  have hkd : 1/(6*K) ≤ d/6 := by
    unfold d
    field_simp
    linarith
  have hke : 0 < 1/(6*K) := by positivity
  have hm1 : m < 1 := by nlinarith
  obtain ⟨w,z,hw,hz,hr⟩ := negative_to_rectangle m x y hm1 hx hxy
  have hw' : |w| ≤ d/6 := by nlinarith [sq_abs w, abs_nonneg w]
  have hz' : |z| ≤ d/6 := by nlinarith [sq_abs z, abs_nonneg z]
  have hs := corner_sum d w z hlow (hw.trans_lt hm1) (hz.trans_lt hm1)
  rw [hr] at hs
  have hpu : 0 < 1-m := by linarith
  refine ⟨d,_,_,_,_,hd,hd', in_zone hd hd' hw' hz', in_zone hd hd' hw' (u:=w) (v:=-z)
      (by rwa [abs_neg]), in_zone hd hd' (u:=-w) (by rwa [abs_neg]) hz',
    in_zone hd hd' (u:=-w) (v:=-z) (by rwa [abs_neg]) (by rwa [abs_neg]),?_,?_,?_⟩
  · unfold corner; ring
  · rw [hs,div_le_div_iff₀ hlow (mul_pos hlow hpu)]
    linarith [mul_pos hlow hm]
  · rw [hs]
    have hF' : (1-d)*(1-m)*(4*((N:ℚ)+5)-t)=16 := by
      unfold d
      field_simp
      linear_combination hF
    rw [show 4/((1-d)*(1-m)) = (4*((N:ℚ)+5)-t)/4 by
      apply (div_eq_iff (mul_pos hlow hpu).ne').mpr
      linear_combination -hF'/4]
    unfold d
    field_simp
    ring

theorem all_for_target {N : ℕ}
    (src : NegativePoint (4*((N:ℚ)+5)) (width (4*((N:ℚ)+5)))) :
    ∀ n : ℕ, 5 ≤ n → Solves n N := by
  obtain ⟨_,_,_,_,_,h⟩ := fixed_seed src
  exact h.family

theorem upper_of_single (src : SinglePointInput) : Universal 5 := by
  intro n hn N hN
  induction N, hN using Nat.le_induction with
  | base => exact solves_two n hn
  | succ N h _ => exact all_for_target (src (N+1) (by omega)) n hn

theorem least_of_single (src : SinglePointInput) :
    IsLeast {g : ℕ | Universal g} 5 :=
  ⟨upper_of_single src,fun _ h => threshold_lower h⟩

theorem PointInput_suffices (h : PointInput) : SinglePointInput :=
  fun N hN => h N hN _ (by unfold width; positivity)

end DotsExact
#print axioms DotsExact.fixed_seed
#print axioms DotsExact.all_for_target
#print axioms DotsExact.upper_of_single
#print axioms DotsExact.least_of_single
#print axioms DotsExact.PointInput_suffices

