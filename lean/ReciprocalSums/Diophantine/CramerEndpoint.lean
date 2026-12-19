import ReciprocalSums.Diophantine.ProfileBridge
import ReciprocalSums.Diophantine.CramerCap

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

variable {X D r H q w : ℕ} {B : ℝ}

/-- Adjacent cutoffs are not identified until the possible boundary prime
has been paid for. This is uniform on one integer interval, not a partition. -/
def singletonPrice (B : ℝ) (q n : ℕ) := (if q ∣ n then B else 0) + 2*B/(q:ℝ)

theorem singleton_nonneg (hb : 0 ≤ B) (q n : ℕ) : 0 ≤ singletonPrice B q n := by
  unfold singletonPrice
  split <;> positivity

theorem edge_abs (h : w ≤ q) (h' : q ≤ w+1) (hq : 2 ≤ q)
    (hw : ∀ x, |model w x| ≤ B) (n : ℕ) :
    |model q n - model w n| ≤ singletonPrice B q n := by
  have hb := (abs_nonneg _).trans (hw 1)
  have hs := singleton_nonneg hb q n
  by_cases he : q=w
  · simpa only [he,sub_self,abs_zero] using hs
  have heq : q=w+1 := by omega
  have hh (x : ℤ) : model q x = if q.Prime then oneFactor q x * model w x else model w x := by
    have he' : q.primesLE = if q.Prime then insert q w.primesLE else w.primesLE := by
      rw [heq,Nat.primesLE_succ]
    have hn : q ∉ w.primesLE := fun hq => by have := (Nat.mem_primesLE.mp hq).1;omega
    unfold model cramer
    rw [he']
    split <;> simp only [prod_insert hn]
  rw [hh]
  split
  · by_cases hd : q ∣ n
    · have hd' : (q:ℤ) ∣ (n:ℤ) := by exact_mod_cast hd
      rw [oneFactor,ite_eq_left hd',zero_mul,zero_sub,abs_neg,singletonPrice,ite_eq_left hd]
      exact (hw _).trans (le_add_of_nonneg_right (by positivity))
    · have hd' : ¬(q:ℤ) ∣ (n:ℤ) := by exact_mod_cast hd
      have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      have hq0 : (0:ℝ) < q := by linarith
      have hden : (0:ℝ) < (q:ℝ)-1 := by linarith
      have he'' : ReciprocalSums.Arithmetic.Local.normalizer q - 1 = 1/((q:ℝ)-1) := by
        unfold ReciprocalSums.Arithmetic.Local.normalizer
        field_simp
        ring
      rw [oneFactor,ite_eq_right hd',← sub_one_mul,abs_mul,he'',abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/((q:ℝ)-1)),
          singletonPrice,ite_eq_right hd,zero_add]
      refine (mul_le_mul_of_nonneg_left (hw _) (by positivity)).trans ?_
      field_simp
      nlinarith
  · rwa [sub_self,abs_zero]

theorem count_multiples (H q : ℕ) :
    ((range (H+1)).filter (q ∣ ·)).card ≤ H/q+1 := by
  let A := (range (H+1)).filter (q ∣ ·)
  have hi : Set.InjOn (fun n => n/q) ↑A := by
    intro m hm n hn h
    change m/q=n/q at h
    rw [←Nat.mul_div_cancel' (mem_filter.mp hm).2,←Nat.mul_div_cancel' (mem_filter.mp hn).2,h]
  refine (card_le_card_of_injOn (t:=range (H/q+1)) (fun n => n/q) ?_ hi).trans_eq (card_range _)
  intro n hn
  have hn' : n ≤ H := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn'))

theorem singleton_total (hb : 0 ≤ B) (hq : 2 ≤ q) (hh : q ≤ H) :
    (∑ n ∈ range (H+1), singletonPrice B q n) ≤ 6 * B * H / q := by
  have h0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hh' : (q:ℝ) ≤ H := by exact_mod_cast hh
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H by omega)
  have hd : ((H/q:ℕ):ℝ)*(q:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H q
  unfold singletonPrice
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_multiples H q)) hb)
      le_rfl).trans ?_
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd hb, mul_le_mul_of_nonneg_left hh' hb,
    mul_le_mul_of_nonneg_left hH hb]

theorem adjacent_profiles (hd : H ≤ 2*D*X) (h : w ≤ q) (h' : q ≤ w+1)
    (hq : 2 ≤ q) (hh : q ≤ H) (hb : 1 ≤ B)
    (hw : ∀ x, |model w x| ≤ B) (hu : ∀ x, |model q x| ≤ B) (r : ℕ) :
    |profileMoment D X r (support H (model q)) - profileMoment D X r (support H (model w))| ≤
      B^(2^(r+1)) * (2:ℝ)^(r+1) * (4*(H:ℝ)+1)^(r+1) *
      (6*B*H/q) / (X:ℝ)^(r+2) := by
  have hb0 := zero_le_one.trans hb
  refine (supported_l1 hd r (model q) (model w) hb (fun x _ _ => hu x)
    (fun x _ _ => hw x) (singletonPrice B q) (singleton_nonneg hb0 q) ?_).trans ?_
  · intro x hx _
    have := edge_abs h h' hq hw x.toNat
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at this
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (singleton_total hb0 hq hh) (by positivity)) (by positivity)

theorem zero_profile (D X r H : ℕ) : profileMoment D X r (support H 0) = 0 := by
  have hz : clip (2*D*X) (support H 0) = 0 := by
    funext x
    simp [clip,support,ReciprocalSums.MeanValues.Cube.restrict,realWeight]
  rw [profileMoment,hz,zero_int,zero_div]

theorem adjacent_difference (hd : H ≤ 2*D*X) (h : w ≤ q) (h' : q ≤ w+1)
    (hq : 2 ≤ q) (hh : q ≤ H) (hb : 1 ≤ B)
    (hw : ∀ x, |model w x| ≤ B) (hu : ∀ x, |model q x| ≤ B) (r : ℕ) :
    profileMoment D X r (support H (model q - model w)) ≤
      (2*B)^(2^(r+1)) * (2:ℝ)^(r+1) * (4*(H:ℝ)+1)^(r+1) *
      (6*B*H/q) / (X:ℝ)^(r+2) := by
  have hb0 := zero_le_one.trans hb
  have hs (x : ℤ) (_ : 1 ≤ x) (_ : x ≤ (H:ℤ)) : |(model q - model w) x| ≤ 2*B :=
    (abs_sub (model q x) (model w x)).trans ((add_le_add (hu x) (hw x)).trans_eq (two_mul _).symm)
  have ht (x : ℤ) (hx : 1 ≤ x) (_ : x ≤ (H:ℤ)) :
      |(model q - model w) x - (0:ℤ → ℝ) x| ≤ singletonPrice B q x.toNat := by
    have := edge_abs h h' hq hw x.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at this
    simpa using this
  have hg := supported_l1 hd r _ 0 (by linarith : 1 ≤ 2*B) hs
    (by intros; simp;linarith) _ (singleton_nonneg hb0 q) ht
  rw [zero_profile,sub_zero] at hg
  exact (le_abs_self _).trans (hg.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (singleton_total hb0 hq hh) (by positivity)) (by positivity)))

end ReciprocalSums.Diophantine.PrimeProfile
