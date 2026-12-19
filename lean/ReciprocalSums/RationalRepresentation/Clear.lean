import ReciprocalSums.RationalRepresentation.Tile
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-! Integral representatives without changing the rational point.  The
last equality is the original omitted-index sum, including its denominators. -/
namespace ReciprocalSums.RationalRepresentation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000

variable {n : ℕ}

def natLift (x : Fin n → ℕ) : Fin n → ℝ :=
  fun i => (x i:ℝ) / (∑ j, (x j:ℝ))

def prim (x : Fin n → ℕ) : Prop := Finset.univ.gcd x = 1

private theorem positive_multiple {z : Fin n → ℚ} (hz : ∀ i, 0 < z i) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : Fin n → ℕ, ∀ i, (y i:ℚ) = d*z i := by
  let d := ∏ i, (z i).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (z i).den_pos)
  refine ⟨d,hd,?_⟩
  have h (i : Fin n) : ∃ x : ℕ, (x:ℚ) = d*z i := by
    obtain ⟨c,hc⟩ := (show (z i).den ∣ d from
      Finset.dvd_prod_of_mem (fun j => (z j).den) (Finset.mem_univ i))
    have hn : 0 ≤ (z i).num := (Rat.num_pos.mpr (hz i)).le
    have hn' : ((z i).num.natAbs:ℚ) = ((z i).num:ℚ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn]
    have hi : 0 < ((z i).den:ℚ) := by exact_mod_cast (z i).den_pos
    refine ⟨(z i).num.natAbs*c,?_⟩
    rw [hc,Nat.cast_mul,Nat.cast_mul,hn']
    have hn'' : ((z i).num:ℚ) = z i * ((z i).den:ℚ) :=
      (div_eq_iff hi.ne').mp (Rat.num_div_den (z i))
    rw [hn'']
    ring
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

theorem primitive_ray {z : Fin n → ℚ} (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1) :
    ∃ (x : Fin n → ℕ) (c : ℚ), 0 < c ∧ prim x ∧ ∀ i, (x i:ℚ) = c*z i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨d,hd,y,hy⟩ := positive_multiple hz
  obtain ⟨x,hx,hg⟩ := Finset.extract_gcd y hne
  let g := Finset.univ.gcd y
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have hgp : 0 < (g:ℚ) := by
    obtain ⟨i,hi⟩ := hne
    have hpos : 0 < (y i:ℚ) := (mul_pos hd' (hz i)).trans_eq (hy i).symm
    have hgn : g ≠ 0 := by
      intro he
      have h : y i = g * x i := hx i hi
      rw [he,zero_mul] at h
      rw [h,Nat.cast_zero] at hpos
      exact lt_irrefl _ hpos
    exact_mod_cast Nat.pos_of_ne_zero hgn
  refine ⟨x,(d:ℚ)/g,div_pos hd' hgp,hg,?_⟩
  intro i
  have he : (g:ℚ) * x i = (d:ℚ) * z i := by
    rw [← Nat.cast_mul,← hy i]
    exact congrArg (fun y : ℕ => (y:ℚ)) (hx i (Finset.mem_univ i)).symm
  apply mul_left_cancel₀ hgp.ne'
  rw [he,← mul_assoc,mul_div_cancel₀ _ hgp.ne']

theorem «clear» {z : Fin n → ℚ} (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1)
    (hd : Function.Injective z) :
    ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ Function.Injective x ∧ prim x ∧
      natLift x = lift z ∧
      (∑ i, (x i:ℚ)/(∑ j ∈ Finset.univ.erase i, (x j:ℚ))) =
        ∑ i, z i / (1-z i) := by
  obtain ⟨x,c,hc,hprim,hx⟩ := primitive_ray hz hs
  have ht : ∑ i, (x i:ℚ) = c := by
    simp_rw [hx]
    rw [← Finset.mul_sum,hs,mul_one]
  refine ⟨x,fun i => ?_,?_,hprim,?_,?_⟩
  · exact_mod_cast (show 0 < (x i:ℚ) from (mul_pos hc (hz i)).trans_eq (hx i).symm)
  · intro i j he
    apply hd
    apply mul_left_cancel₀ hc.ne'
    rw [← hx i,← hx j,he]
  · have ht' : ∑ i, (x i:ℝ) = (c:ℝ) := by
      simpa using congrArg (fun r : ℚ => (r:ℝ)) ht
    have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
    funext i
    show (x i:ℝ) / (∑ j, (x j:ℝ)) = (z i:ℝ)
    rw [ht',div_eq_iff hc'.ne',mul_comm]
    exact_mod_cast hx i
  · apply Finset.sum_congr rfl
    intro i _
    have he : (∑ j ∈ Finset.univ.erase i, (x j:ℚ)) = c*(1-z i) := by
      rw [mul_sub,mul_one,← hx i,← ht]
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
    rw [he,hx i,mul_div_mul_left _ _ hc.ne']

end
end ReciprocalSums.RationalRepresentation
