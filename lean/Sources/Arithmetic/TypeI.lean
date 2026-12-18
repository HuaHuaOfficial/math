import AstraShortToMixed
import AstraExceptional

/-!
Small-modulus Type I in an integer box. A periodic factor is annihilated
by one extra direction of step q. There is no Fourier expansion of the
mask and no summation over residue classes.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

variable {P : ℕ} [NeZero P]

omit [NeZero P] in
theorem dir_inj {d : ℤ} {H : ℕ} (hd : d ≠ 0) (hP : d.natAbs * (2*H) < P) :
    Set.InjOn (dir P d) (short H) := by
  intro x hx y hy he
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  have hu : (x-y).natAbs ≤ 2*H := by omega
  have h0 : ((d*(x-y):ℤ):ZMod P) = 0 := by
    rw [mul_sub,Int.cast_sub]
    exact sub_eq_zero.mpr he
  have hs := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h0)
  rw [Int.natAbs_natCast,Int.natAbs_mul] at hs
  by_contra hne
  have hm : 0 < d.natAbs * (x-y).natAbs := Nat.mul_pos (by omega) (by omega)
  exact (not_le_of_gt ((Nat.mul_le_mul_left _ hu).trans_lt hP)) (Nat.le_of_dvd hm hs)

theorem collision_of_inj {G U : Type*} [AddCommGroup G] [Fintype G] {S : Finset U} (hS : S.Nonempty)
    (v : U → G) (hv : Set.InjOn v S) :
    collision S v ≤ (Fintype.card G:ℝ)/S.card := by
  apply collision_le _ hS
  intro t
  have hc : (S.filter fun x => v x = t).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    exact hv hx1 hy1 (hx2.trans hy2.symm)
  unfold mass
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)) (by positivity)

def smallLoss (P : ℕ) (a : ℤ × ℤ) (n m H s : ℕ) : ℝ :=
  ((projectionCost P a n * projectionCost P a m)^2)^(2^s) *
    ((P:ℝ)/(2*H+1))^(2*(2^s-1))

theorem short_loss (H : ℕ) (a : ℤ × ℤ) (L : List (Line ℤ))
    (hdet : ∀ t ∈ L, det a t.1 ≠ 0 ∧ (det a t.1).natAbs * (2*H) < P) :
    loss (short H) (detDirs P a L) ≤ ((P:ℝ)/(2*H+1))^(2*(2^L.length-1)) := by
  have hh : (detDirs P a L).length = L.length := by simp [detDirs]
  conv_rhs => rw [← hh]
  apply loss_le
  intro v hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
  obtain ⟨h1,h2⟩ := hdet t ht
  simpa only [ZMod.card,short_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    collision_of_inj (short_nonempty H) (dir P (det a t.1)) (dir_inj h1 h2)

theorem small_typeI_factored (l : ℤ) (n m H J : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (f : ZMod P → ℂ) (hf : OneBound f) (L : List (Line ℤ))
    (g : ℤ × ℤ → ℂ) (hg : Factored (steps L) g) (hJ : ∀ t ∈ L, height t.1 ≤ J)
    (hdet : ∀ t ∈ L, det a t.1 ≠ 0 ∧ (det a t.1).natAbs * (2*H) < P) :
    ‖𝔼 x ∈ square l n, g x * f (proj P a x)‖^(2^(2*L.length+2)) ≤
      smallLoss P a n m H L.length * gowers (1+L.length) f +
        2^L.length * totalError n m H J L.length := by
  have he := short_to_mixed_factored l n m H J a ha hm hmn hP f hf L g hg hJ
  have hn := ha.trans_le (hm.trans hmn)
  have h1 := avg_le_one _ (square_nonempty l hn) _
    (fun x _ => (hg.oneBound.mul (b := fun x => f (proj P a x)) (fun _ => hf _)) x)
  have hd : 0 ≤ totalError n m H J L.length := by
    have : 0 ≤ (2:ℝ)^L.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold totalError
    positivity
  have hp := pow_two_le_error (pow_nonneg (norm_nonneg _) (2^(L.length+2)))
    (pow_le_one₀ (norm_nonneg _) h1) hd he L.length
  rw [show 2*L.length+2=L.length+2+L.length by omega,pow_add (2:ℕ) (L.length+2),pow_mul]
  refine hp.trans (add_le_add_left ?_ _)
  have hmixed := mixed_le_gowers (short H) (short_nonempty H) 1 (detDirs P a L) hf
  rw [show (detDirs P a L).length = L.length by simp [detDirs]] at hmixed
  rw [mul_pow,smallLoss,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hmixed.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (short_loss H a L hdet) (gowers_nonneg _ _)


def maskDirection (a : ℤ × ℤ) (q : ℕ) : ℤ × ℤ :=
  if a.1 = 0 then (q,0) else (0,q)

theorem mask_height (a : ℤ × ℤ) (q : ℕ) :
    height (maskDirection a q) = q := by
  unfold maskDirection
  split <;> simp [height]

theorem mask_det (a : ℤ × ℤ) (q : ℕ) (ha : 0 < height a) (hq : 0 < q) :
    det a (maskDirection a q) ≠ 0 ∧ (det a (maskDirection a q)).natAbs ≤ height a * q := by
  unfold maskDirection
  have hq' : q ≠ 0 := by omega
  split
  · rename_i h
    have h2 : a.2 ≠ 0 := by unfold height at ha; omega
    simp [det,height,h,hq',h2,Int.natAbs_mul]
  · rename_i h
    simp [det,h,hq',Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)

def residue (q : ℕ) (x : ℤ × ℤ) : ZMod q × ZMod q := (x.1,x.2)

theorem mask_fixed (a x : ℤ × ℤ) (q : ℕ) (h : ℤ) :
    residue q (x + perp (maskDirection a q) h) = residue q x := by
  unfold maskDirection
  split <;> simp [residue,perp]

/-- A single periodic mask selects any set of pairs of coordinate residues.
    It costs just one extra direction. -/
theorem small_typeI (l : ℤ) (n m H J q : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (f : ZMod P → ℂ) (hf : OneBound f) (L : List (Line ℤ))
    (hL : ∀ t ∈ L, OneBound t.2) (hJ : ∀ t ∈ L, height t.1 ≤ J)
    (hdet : ∀ t ∈ L, det a t.1 ≠ 0 ∧ (det a t.1).natAbs * (2*H) < P)
    (hq : 0 < q) (hqP : height a * q * (2*H) < P)
    (w : ZMod q × ZMod q → ℂ) (hw : OneBound w) :
    ‖𝔼 x ∈ square l n, (w (residue q x) * lineProd L x) * f (proj P a x)‖^(2^(2*(L.length+1)+2)) ≤
      smallLoss P a n m H (L.length+1) * gowers (1+(L.length+1)) f +
        2^(L.length+1) * totalError n m H (max J q) (L.length+1) := by
  let t : Line ℤ := (maskDirection a q, fun _ => 1)
  let g := fun x => w (residue q x) * lineProd L x
  have hg : Factored (steps (t::L)) g := by
    exact Factored.cons (v := perp (maskDirection a q)) (a := fun x => w (residue q x))
      (fun _ => hw _) (fun x h => by rw [mask_fixed]) (line_factored L hL)
  refine small_typeI_factored l n m H (max J q) a ha hm hmn hP f hf (t::L) g hg ?_ ?_
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (mask_height a q).le.trans (le_max_right _ _)
    · exact (hJ b hb).trans (le_max_left _ _)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨hl,hr⟩ := mask_det a q ha hq
      exact ⟨hl,(Nat.mul_le_mul_right _ hr).trans_lt hqP⟩
    · exact hdet b hb

end AstraMean
#check AstraMean.small_typeI
#print axioms AstraMean.small_typeI
#check AstraMean.small_typeI_factored
#print axioms AstraMean.dir_inj
#print axioms AstraMean.short_loss
#print axioms AstraMean.small_typeI_factored
