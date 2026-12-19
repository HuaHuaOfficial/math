import ReciprocalSums.DyadicPlaces.Curve

/-! Difference chords on the positive branch. Compactness is used only
for a subsequence of fractional coordinates in the closed real unit interval. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2

variable {A B x y X Y t : ℚ}

lemma chord_norm (h : On A B x y) (H : On A B X Y)
    (hx : Large A B x) (hX : Large A B X) (hsize : d₂ x < d₂ X)
    (ht : t*(X-x)^2 = x*X*(x+X+2*A)+B*(x+X)-2*y*Y) :
    d₂ t = d₂ x := by
  have rx : 1 < d₂ x := hx.1
  have rX : 1 < d₂ X := hX.1
  have px : 0 < d₂ x := by linarith
  have pX : 0 < d₂ X := by linarith
  have hd : d₂ (x+X) = d₂ X := by rw [add_comm]; exact dlead hsize
  have hd' : d₂ (x+X+2*A) = d₂ X := by
    rw [dlead,hd]
    rw [hd,padicNorm.mul,dtwo]
    nlinarith [hX.2.1,padicNorm.nonneg (p:=2) A]
  have hm : d₂ (x*X*(x+X+2*A)) = d₂ x * d₂ X ^ 2 := by
    rw [padicNorm.mul,hd',padicNorm.mul];ring
  have hb : d₂ (B*(x+X)) < d₂ (x*X*(x+X+2*A)) := by
    rw [hm,padicNorm.mul,hd, sq,←mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_trans hx.2.2 (by nlinarith)) pX
  have hy : d₂ (2*y*Y) < d₂ (x*X*(x+X+2*A)) := by
    rw [hm]
    have hc : (d₂ (2*y*Y))^2 < (d₂ x * (d₂ X)^2)^2 := by
      rw [padicNorm.mul,padicNorm.mul,dtwo,mul_pow,mul_pow,norm_y h hx,norm_y H hX]
      convert mul_lt_mul_of_pos_right (show (1/2:ℚ)^2*d₂ x < d₂ X by linarith)
        (show 0 < (d₂ x)^2 * (d₂ X)^3 by positivity) using 1 <;> ring
    by_contra! hh
    exact (not_le.mpr hc) (pow_le_pow_left₀ (by positivity) hh _)
  have ht' := congrArg (padicNorm 2) ht
  rw [padicNorm.mul,dpow,dsub hsize,dsub (by rwa [dlead hb]),dlead hb,hm] at ht'
  exact mul_right_cancel₀ (by positivity : (d₂ X)^2 ≠ 0) ht'

def frame (x : ℚ) : ℚ := x/(1+x)

lemma chord_size (ha : 0 ≤ A) (hb : 1 ≤ B) (hx : 0 < x) (hX : 0 < X) (hn : x ≠ X)
    (hy : 0 ≤ y*Y)
    (ht : t*(X-x)^2 = x*X*(x+X+2*A)+B*(x+X)+2*y*Y) :
    1 ≤ (1+3*t)*|frame X-frame x| := by
  have d : 0 < |X-x| := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hs : |X-x| ≤ x+X := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have he : x+X ≤ |X-x|+2*(1+x*X) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (X-x),mul_pos hx hX,mul_nonneg d.le (show 0 ≤ 1+x*X by positivity),
      sq_nonneg (x*X)]
  have ht0 : (x+X)*(1+x*X) ≤ t*|X-x|^2 := by
    rw [sq_abs,ht]
    nlinarith [mul_nonneg (show 0 ≤ x*X by positivity) ha,
      mul_nonneg (show 0 ≤ B-1 by linarith) (show 0 ≤ x+X by positivity)]
  rw [frame,frame,show X/(1+X)-x/(1+x)=(X-x)/((1+x)*(1+X)) by field_simp;ring,
      abs_div,abs_of_pos (show 0 < (1+x)*(1+X) by positivity),←mul_div_assoc,
      le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ d).mp
  linarith [mul_le_mul_of_nonneg_right he d.le,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+x*X by positivity)]

/-- Arbitrarily large in both absolute values, without any scan of inputs. -/
theorem joint_escape (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : On A B x y) (hx : Large A B x) (M : ℚ) (hM : 0 < M) :
    ∃ X Y, On A B X Y ∧ M < X ∧ M < d₂ X := by
  have seq : ∀ n : ℕ, ∃ X Y, On A B X Y ∧ 0 < X ∧ 0 ≤ Y ∧ d₂ X = 4^(n+1)*d₂ x := by
    intro n
    have step : ∀ u v, On A B u v → Large A B u →
        ∃ a b, On A B a b ∧ 0 < a ∧ 0 ≤ b ∧ d₂ a = 4*d₂ u := by
      intro u v huv hl
      obtain ⟨a,b,hb,ha,he⟩ := grow huv hl
      exact ⟨a,|b|,by unfold On;rw [sq_abs,hb],ha,abs_nonneg _,he⟩
    induction n with
    | zero => simpa using step x y h hx
    | succ n ih =>
      obtain ⟨u,v,hu,hv,_,he⟩ := ih
      have hh : d₂ x ≤ d₂ u := by
        rw [he];exact le_mul_of_one_le_left (padicNorm.nonneg _) (one_le_pow₀ (by norm_num))
      obtain ⟨a,b,hab,hpa,hpb,he'⟩ :=
        step u v hu ⟨hx.1.trans_le hh,hx.2.1.trans_le hh,hx.2.2.trans_le hh⟩
      refine ⟨a,b,hab,hpa,hpb,?_⟩
      rw [he',he,pow_succ 4 (n+1)];ring
  choose X Y hxy hp hY hs using seq
  have hm : StrictMono (fun n => d₂ (X n)) := by
    intro i j hij
    change d₂ (X i) < d₂ (X j)
    rw [hs,hs]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega))
      (by linarith [hx.1])
  have hbig (i : ℕ) : Large A B (X i) := by
    have hh : d₂ x ≤ d₂ (X i) := by
      rw [hs];exact le_mul_of_one_le_left (padicNorm.nonneg _) (one_le_pow₀ (by norm_num))
    exact ⟨hx.1.trans_le hh,hx.2.1.trans_le hh,hx.2.2.trans_le hh⟩
  let f : ℕ → ℝ := fun n => frame (X n)
  have hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    have hn := hp n
    have h1 : 0 ≤ frame (X n) := by unfold frame; positivity
    have h2 : frame (X n) ≤ 1 := by
      unfold frame
      rw [div_le_iff₀ (by positivity)];linarith
    unfold f
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  obtain ⟨a,_,φ,hφ,ha'⟩ := isCompact_Icc.tendsto_subseq hf
  have he : (0:ℝ) < (↑(1/(1+3*M)) : ℝ) := by positivity
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp ha'.cauchySeq _ he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (show (1:ℚ)<4 by norm_num)
  let i := φ (j+n)
  let l := φ (j+n+1)
  have hil : i < l := hφ (by omega)
  have hne : X i ≠ X l := fun e => (hm hil).ne (congrArg _ e)
  have hneg : On A B (X l) (-Y l) := by unfold On;rw [neg_sq, hxy]
  obtain ⟨t,z,ht,ht1,-⟩ := chord (hxy i) hneg hne.symm
  have had := chord_norm (hxy i) hneg (hbig i) (hbig l) (hm hil) ht1
  have hdist : |frame (X l)-frame (X i)| < 1/(1+3*M) := by
    have h0 := hj (j+n+1) (by omega) (j+n) (by omega)
    simp only [Function.comp_apply,Real.dist_eq,f,←Rat.cast_sub,←Rat.cast_abs,Rat.cast_lt] at h0
    exact h0
  rw [mul_neg,sub_neg_eq_add] at ht1
  have hsize := chord_size ha hb (hp i) (hp l) hne (mul_nonneg (hY i) (hY l)) ht1
  refine ⟨t,z,ht,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hdist
    by_contra! hm'
    linarith [mul_le_mul_of_nonneg_right hm' (abs_nonneg (frame (X l)-frame (X i)))]
  · rw [had,hs]
    have hi : n ≤ i+1 := Nat.le_succ_of_le ((Nat.le_add_left n j).trans (hφ.id_le (j+n)))
    exact hn.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) hi).trans
      (le_mul_of_one_le_right (by positivity) hx.1.le))

end ReciprocalSums.Diophantine.Dyadic
