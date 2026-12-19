import ReciprocalSums.Arithmetic.Physical
import Mathlib.Algebra.Order.Chebyshev
open scoped Classical BigOperators ComplexConjugate
open Finset Filter ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields.VdC
set_option autoImplicit false
variable {X J m b r : ℕ} {f : ℤ → ℂ} {g : ℤ → Prop} {W : ℝ}


/-- A cutoff with at most b boundary losses per translation through
    one period. This is global; no parameter partition or sampling. -/
def Boundary (m b : ℕ) (g : ℤ → Prop) : Prop :=
  ∀ j : ℕ, ∃ T : Finset ℤ, T.card ≤ b*j ∧
    ∀ x : ℤ, x ∉ T → (g x ↔ g (x-(m*j:ℕ)))

theorem Boundary.diff (h : Boundary m b g) (u : ℤ) :
    Boundary m (2*b) (fun x => g x ∧ g (x+u)) := by
  intro j
  obtain ⟨T,ht,hh⟩ := h j
  refine ⟨T ∪ T.image (fun x => x-u),?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [mul_assoc,two_mul]
    exact Nat.add_le_add ht (card_image_le.trans ht)
  · intro x hx
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hx)
    have hxu : x+u ∉ T := fun h => hb (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
    exact and_congr (hh _ ha) (by simpa only [sub_add_eq_add_sub] using hh _ hxu)

def restrict (g : ℤ → Prop) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  if g x then f x else 0

theorem delta_restrict (g : ℤ → Prop) (f : ℤ → ℂ) (u : ℤ) :
    delta u (restrict g f) = restrict (fun x => g x ∧ g (x+u)) (delta u f) := by
  funext x
  by_cases hg : g x <;> by_cases hg' : g (x+u) <;>
    simp [delta,restrict,hg,hg']

theorem delta_bdd (hf : OneBound f) (u : ℤ) : OneBound (delta u f) := by
  intro x
  rw [delta,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (hf x) (hf _) (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem confined_shift (hf : confined X f) (t : ℤ) (ht : t.natAbs ≤ X) :
    ∑ x ∈ short (2*X), f (x+t) = ∑ x ∈ short X, f x := by
  have hi : Set.InjOn (fun x : ℤ => x+t) (short (2*X)) :=
    (fun _ _ _ _ h => add_right_cancel h)
  rw [← Finset.sum_image hi]
  symm
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    exact mem_image.mpr ⟨x-t,mem_Icc.mpr ⟨by omega,by omega⟩,sub_add_cancel _ _⟩
  · intro y _ hy
    by_contra h
    have hh := hf _ h
    exact hy (mem_Icc.mpr ⟨by omega,by omega⟩)

def wave (f : ℤ → ℂ) (m J : ℕ) (x : ℤ) :=
  ∑ j ∈ range J, f (x+(m*j:ℕ))

theorem shift_le (hm : m*J ≤ X) {j : ℕ} (hj : j ∈ range J) :
    ((m*j:ℕ) : ℤ).natAbs ≤ X := by
  rw [Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (mem_range.mp hj).le).trans hm

theorem cut_shift (h : Boundary m b g) (hf : confined X f) (h1 : OneBound f)
    (hm : m*J ≤ X) {j : ℕ} (hj : j ∈ range J) :
    ‖(∑ x ∈ short X, restrict g f x) -
      ∑ x ∈ short (2*X), restrict g (fun y => f (y+(m*j:ℕ))) x‖ ≤ b*(J:ℝ) := by
  let t := ((m*j:ℕ):ℤ)
  let F := fun x : ℤ => if g (x-t) then f x else 0
  have hF : confined X F := by
    intro x h
    exact hf x (fun hx => h (by simp [F,hx]))
  have he : (∑ x ∈ short (2*X), restrict g (fun y => f (y+(m*j:ℕ))) x) =
      ∑ x ∈ short X, F x := by
    rw [← confined_shift hF t (shift_le hm hj)]
    simp only [F,t,add_sub_cancel_right,restrict]
  rw [he,← sum_sub_distrib]
  obtain ⟨T,hT,ht⟩ := h j
  have he' : ∑ x ∈ short X, (restrict g f x - F x) =
      ∑ x ∈ short X ∩ T, (restrict g f x - F x) := by
    symm
    refine sum_subset inter_subset_left (fun x hx hy => ?_)
    have hx' : x ∉ T := fun he => hy (mem_inter.mpr ⟨hx,he⟩)
    simp only [restrict,F,t,ht x hx',sub_self]
  rw [he']
  calc
    _ ≤ ∑ _x ∈ short X ∩ T, (1:ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun x _ => ?_))
      by_cases h0 : g x <;> by_cases h2 : g (x-t) <;> simp [h0,h2,F,restrict,h1 x]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card inter_subset_right).trans
        (hT.trans (Nat.mul_le_mul_left b (mem_range.mp hj).le))

theorem cut_average (h : Boundary m b g) (hf : confined X f) (h1 : OneBound f)
    (hm : m*J ≤ X) :
    (J:ℝ) * ‖∑ x ∈ short X, restrict g f x‖ ≤
      b * (J:ℝ)^2 + ∑ x ∈ short (2*X), ‖wave f m J x‖ := by
  set T := ∑ x ∈ short X, restrict g f x
  have hl : ‖∑ j ∈ range J, (T -
      ∑ x ∈ short (2*X), restrict g (fun y => f (y+(m*j:ℕ))) x)‖ ≤ b*(J:ℝ)^2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j hj => cut_shift h hf h1 hm hj)).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm] at hl
  have ht : ‖(J:ℂ)*T‖ = (J:ℝ)*‖T‖ := by rw [norm_mul,Complex.norm_natCast]
  rw [← ht]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hl ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases hg : g x <;> simp [hg,restrict,wave]
def pairAt (X : ℕ) (f : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ x ∈ short X, delta h f x

def gap (m j k : ℕ) : ℤ := ((m*k:ℕ):ℤ) - (m*j:ℕ)

theorem wave_expand (hf : confined X f) (hm : m*J ≤ X) :
    (∑ x ∈ short (2*X), ‖wave f m J x‖^2) =
      ‖∑ j ∈ range J, ∑ k ∈ range J, pairAt X f (gap m j k)‖ := by
  have he (x : ℤ) : ((‖wave f m J x‖:ℂ)^2) =
      ∑ j ∈ range J, ∑ k ∈ range J, delta (gap m j k) f (x+(m*j:ℕ)) := by
    rw [← Complex.mul_conj',wave,map_sum,Finset.sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [delta,gap]
    congr 3
    ring
  have hsum : (((∑ x ∈ short (2*X), ‖wave f m J x‖^2:ℝ):ℂ)) =
      ∑ j ∈ range J, ∑ k ∈ range J, pairAt X f (gap m j k) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => confined_shift (hf.diff_closed (gap m j k)) _
      (shift_le hm hj))
  rw [← hsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem pair_sum (X : ℕ) (f : ℤ → ℂ) (hm : m*J ≤ X) (hmp : 0 < m) (hW : 0 < W)
    {j : ℕ} (hj : j ∈ range J) :
    (∑ k ∈ range J, ‖pairAt X f (gap m j k)‖) ≤ J*W + integerMoment X 1 f / W := by
  have hi : Set.InjOn (gap m j) (range J) := by
    intro a ha b hb he
    unfold gap at he
    have hmul : ((m*a:ℕ):ℤ) = ((m*b:ℕ):ℤ) := by omega
    exact Nat.eq_of_mul_eq_mul_left hmp (by exact_mod_cast hmul)
  have hsub : (range J).image (gap m j) ⊆ short (2*X) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have ha := shift_le hm hj
    have hb := shift_le hm hk
    unfold gap
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ ≤ ∑ k ∈ range J, (W + ‖pairAt X f (gap m j k)‖^2 / W) := by
      apply sum_le_sum
      intro k _
      rw [← sub_le_iff_le_add',le_div_iff₀ hW]
      nlinarith [sq_nonneg (W - ‖pairAt X f (gap m j k)‖)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div,
        ← sum_image (f := fun x => ‖pairAt X f x‖^2) hi]
      gcongr
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem wave_sq (hf : confined X f) (hm : m*J ≤ X) (hmp : 0 < m) (hW : 0 < W) :
    (∑ x ∈ short (2*X), ‖wave f m J x‖)^2 ≤
      (4*(X:ℝ)+1)*(J:ℝ)*(J*W + integerMoment X 1 f / W) := by
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [wave_expand hf hm,short_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  have he : 2*((2:ℝ)*X)+1 = 4*X+1 := by ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range J, (J*W + integerMoment X 1 f / W) :=
      sum_le_sum fun _ hj => (norm_sum_le _ _).trans (pair_sum X f hm hmp hW hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem base_real {z y N J B W T : ℝ} (h1 : J*z ≤ B*J^2 + y)
    (h2 : y^2 ≤ N*J*(J*W + T/W)) (hJ : 0<J) (hW : 0<W) (hz : 0≤z) :
    z^2 ≤ 2*B^2*J^2 + 2*N*W + (2*N/(J*W))*T := by
  have hs := pow_le_pow_left₀ (mul_nonneg hJ.le hz) h1 2
  apply le_of_mul_le_mul_left _ (pow_pos hJ 2)
  calc
    _ = (J*z)^2 := by ring
    _ ≤ 2*(B*J^2)^2 + 2*y^2 := by nlinarith [sq_nonneg (B*J^2-y)]
    _ ≤ 2*(B*J^2)^2 + 2*(N*J*(J*W+T/W)) := by gcongr
    _ = _ := by field_simp; ring

theorem moment_bound (hf : confined X f) (h1 : OneBound f) (h : Boundary m b g)
    (hm : m*J ≤ X) (hJ : 0 < J) (hmp : 0 < m) (hW : 0 < W) (r : ℕ) :
    integerMoment X r (restrict g f) ≤
      (4*(X:ℝ)+1)^r * (2*((2:ℝ)^r*b)^2*J^2 + 2*(4*(X:ℝ)+1)*W)
      + (2*(4*(X:ℝ)+1)/(J*W))*integerMoment X (r+1) f := by
  induction r generalizing g b f with
  | zero =>
    rw [integerMoment,pow_zero,pow_zero,one_mul,one_mul]
    exact base_real (cut_average h hf h1 hm) (wave_sq hf hm hmp hW)
      (by exact_mod_cast hJ) hW (norm_nonneg _)
  | succ r ih =>
    rw [integerMoment]
    simp only [delta_restrict]
    have hstep (u : ℤ) := ih (hf.diff_closed u) (delta_bdd h1 u) (h.diff u)
    refine (sum_le_sum (fun u _ => hstep u)).trans (le_of_eq ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,short_card,← mul_sum,
      show integerMoment X (r+1+1) f = ∑ u ∈ short (2*X), integerMoment X (r+1) (delta u f) from rfl]
    push_cast
    ring

end ReciprocalSums.PrimesInNumberFields.VdC
