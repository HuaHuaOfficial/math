import AstraGowers

/-!
Integral line fibres, including nonprimitive coefficients.
The visible +1 is needed when the size of the box is below the height.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

theorem segment_card (l : ℤ) (n : ℕ) : (segment l n).card = n := by
  rw [segment,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast]

theorem square_card (l : ℤ) (n : ℕ) : (square l n).card = n*n := by
  rw [square,card_product,segment_card]

theorem fibre_dvd {A B u v x y : ℤ} (he : A*u+B*x = A*v+B*y) :
    A ∣ (Int.gcd A B:ℤ) * (y-x) := by
  rw [Int.gcd_eq_gcd_ab]
  refine ⟨Int.gcdA A B * (y-x) + Int.gcdB A B * (u-v),?_⟩
  linear_combination -(Int.gcdB A B) * he

theorem fibre_inj {A B l u v x y : ℤ} (hA : A ≠ 0) (hx : l ≤ x) (hy : l ≤ y)
    (he : A*u+B*x = A*v+B*y)
    (hi : (Int.gcd A B * (x-l).toNat)/A.natAbs =
      (Int.gcd A B * (y-l).toNat)/A.natAbs) : u = v ∧ x = y := by
  let m := Int.gcd A B
  let p := m*(x-l).toNat
  let q := m*(y-l).toNat
  have hd : p % A.natAbs = q % A.natAbs := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Int.natCast_natAbs,abs_dvd]
    simp only [p,q,Nat.cast_mul,Int.toNat_of_nonneg (sub_nonneg.mpr hx),
      Int.toNat_of_nonneg (sub_nonneg.mpr hy)]
    rw [← mul_sub,sub_sub_sub_cancel_right]
    exact fibre_dvd he
  have hpq : p = q := by
    calc
      p = p % A.natAbs + A.natAbs * (p / A.natAbs) := (Nat.mod_add_div _ _).symm
      _ = q % A.natAbs + A.natAbs * (q / A.natAbs) := by rw [hd,show p/A.natAbs=q/A.natAbs from hi]
      _ = q := Nat.mod_add_div _ _
  have hm : 0 < m := by
    by_contra! h
    have hm0 : Int.gcd A B = 0 := Nat.eq_zero_of_le_zero h
    have hh := Int.gcd_dvd_left A B
    simp [hm0,hA] at hh
  have hxy : x = y := by
    have h := Nat.eq_of_mul_eq_mul_left hm hpq
    omega
  subst y
  exact ⟨mul_left_cancel₀ hA (add_right_cancel he),rfl⟩

theorem fibre_card_aux {α : Type*} (S : Finset α) (u x : α → ℤ)
    (hj : ∀ z ∈ S, ∀ w ∈ S, u z = u w → x z = x w → z = w)
    (A B l : ℤ) (n : ℕ) (hA : A ≠ 0)
    (hx : ∀ z ∈ S, x z ∈ segment l n)
    (he : ∀ z ∈ S, ∀ w ∈ S, A*u z+B*x z = A*u w+B*x w) :
    S.card ≤ Int.gcd A B * n / A.natAbs + 1 := by
  let idx := fun z => (Int.gcd A B * (x z-l).toNat)/A.natAbs
  rw [← card_range (Int.gcd A B * n / A.natAbs + 1)]
  refine card_le_card_of_injOn idx ?_ ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_Ico.mp (hx z hz)
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega)))
  · intro z hz w hw h
    obtain ⟨hu,hx'⟩ := fibre_inj hA (mem_Ico.mp (hx z hz)).1 (mem_Ico.mp (hx w hw)).1
      (he z hz w hw) h
    exact hj z hz w hw hu hx'

def content (a : ℤ × ℤ) := Int.gcd a.1 a.2

theorem fibre_card (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (l : ℤ) (n : ℕ)
    (ha : 0 < height a) (hs : S ⊆ square l n)
    (he : ∀ z ∈ S, ∀ w ∈ S, dot a z = dot a w) :
    S.card ≤ content a * n / height a + 1 := by
  unfold content
  rcases le_total a.2.natAbs a.1.natAbs with h|h
  · rw [height,max_eq_left h] at ha ⊢
    exact fibre_card_aux S Prod.fst Prod.snd (fun _ _ _ _ h1 h2 => Prod.ext h1 h2)
      a.1 a.2 l n (by omega) (fun _ hz => (mem_product.mp (hs hz)).2) he
  · rw [height,max_eq_right h] at ha ⊢
    rw [Int.gcd_comm]
    exact fibre_card_aux S Prod.snd Prod.fst (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
      a.2 a.1 l n (by omega) (fun _ hz => (mem_product.mp (hs hz)).1)
      (fun z hz w hw => by simpa only [dot,add_comm] using he z hz w hw)

theorem fibre_scaled (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (l : ℤ) (n : ℕ)
    (ha : 0 < height a) (hs : S ⊆ square l n)
    (he : ∀ z ∈ S, ∀ w ∈ S, dot a z = dot a w) :
    S.card * height a ≤ content a * n + height a := by
  refine (Nat.mul_le_mul_right _ (fibre_card S a l n ha hs he)).trans ?_
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

end AstraMean

#check AstraMean.fibre_card
#check AstraMean.fibre_scaled
#print axioms AstraMean.fibre_inj
#print axioms AstraMean.fibre_card
#print axioms AstraMean.fibre_scaled
