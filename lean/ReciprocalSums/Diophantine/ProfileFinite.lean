import ReciprocalSums.GowersNorms.Domain
import ReciprocalSums.Arithmetic.Physical
import ReciprocalSums.Arithmetic.LogScale
import ReciprocalSums.PrimeEstimates.PrimePowerPerturbation

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile

/-- The actual clipped profile, with [1,H] and every other integer set to zero. -/
def support (H : ℕ) (f : ℤ → ℝ) := realWeight (ReciprocalSums.MeanValues.Cube.restrict H f)

variable {D X H k r : ℕ}

theorem supported_profile (h : H ≤ 2*D*X) (r : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (support H f) =
      (∑ z ∈ valid (r+1) H, cubeProd f z) / (X:ℝ)^(r+2) := by
  have he : clip (2*D*X) (support H f) = support H f := by
    funext x
    by_cases h' : x.natAbs ≤ 2*D*X
    · simp [clip,h']
    · have hx : ¬(1 ≤ x ∧ x ≤ (H:ℤ)) := by omega
      simp [clip,h',support,realWeight,ReciprocalSums.MeanValues.Cube.restrict,hx]
  rw [profileMoment,he,support,moment_valid h]

theorem prod_cap {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ B) : |∏ i ∈ s, f i| ≤ B^s.card := by
  rw [abs_prod]
  simpa only [prod_const] using Finset.prod_le_prod₀ (fun i _ => abs_nonneg (f i)) hf

theorem prod_l1 {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ B^s.card * ∑ i ∈ s, |f i-g i| := by
  classical
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hf' : ∀ j ∈ s, |f j| ≤ B := fun j hj => hf j (mem_insert_of_mem hj)
    have hg' : ∀ j ∈ s, |g j| ≤ B := fun j hj => hg j (mem_insert_of_mem hj)
    rw [prod_insert his,prod_insert his,card_insert_of_notMem his,sum_insert his]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i-g i)*(∏ j ∈ s, g j) + f i*((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_add]
    apply add_le_add
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((prod_cap s g hg').trans (pow_le_pow_right₀ hB (Nat.le_succ _))) (abs_nonneg _)
    · rw [pow_succ',mul_assoc]
      exact mul_le_mul (hf i (mem_insert_self _ _)) (ih hf' hg') (abs_nonneg _) hB0

/-- Fixing a vertex and all directions determines the whole integer cube. -/
theorem vertex_price (v : Vertex k) (H : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∑ z ∈ valid k H, a (eval v z).toNat) ≤
       ((4*(H:ℝ)+1)^k) * ∑ n ∈ range (H+1), a n := by
  let φ : Point k ℤ → (Fin k → ℤ) × ℕ := fun z => (z.2, (eval v z).toNat)
  let T := directions k (2*H) ×ˢ range (H+1)
  have hi : Set.InjOn φ ↑(valid k H) := by
    rintro ⟨x,h⟩ hx ⟨y,g⟩ hy he
    have he1 : h=g := congrArg Prod.fst he
    subst g
    have hs : (eval v (x,h)).toNat = (eval v (y,h)).toNat := congrArg Prod.snd he
    have hx' := (between_iff _).mp (mem_valid.mp hx) v
    have hy' := (between_iff _).mp (mem_valid.mp hy) v
    have hs' : eval v (x,h) = eval v (y,h) := by omega
    simp only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,add_left_inj] at hs'
    rw [hs']
  have ht : (valid k H).image φ ⊆ T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hh := (between_iff _).mp (mem_valid.mp hz) v
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).2,
      mem_range.mpr (show (eval v z).toNat < H+1 by omega)⟩
  refine (sum_le_sum_of_injOn (g := fun p => a p.2) φ hi ht (fun _ _ => le_rfl)
    (fun x _ _ => ha x.2)).trans_eq ?_
  unfold T
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,direction_card]
  push_cast
  ring

theorem supported_l1 (h : H ≤ 2*D*X) (r : ℕ) (f g : ℤ → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |f x| ≤ B)
    (hg : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |g x| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hd : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |f x - g x| ≤ a x.toNat) :
    |profileMoment D X r (support H f) - profileMoment D X r (support H g)| ≤
      B^(2^(r+1)) * (2:ℝ)^(r+1) * (4*(H:ℝ)+1)^(r+1) *
        (∑ n ∈ range (H+1), a n) / (X:ℝ)^(r+2) := by
  have hb := zero_le_one.trans hB
  rw [supported_profile h, supported_profile h, ←sub_div, ←sum_sub_distrib, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)^(r+2))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : (univ : Finset (Vertex (r+1))).card = 2^(r+1) := by
    simp [Vertex]
  calc
    _ ≤ ∑ z ∈ valid (r+1) H, B^(2^(r+1)) * ∑ v : Vertex (r+1), a (eval v z).toNat := by
      refine sum_le_sum ?_
      intro z hz
      have hh := (between_iff _).mp (mem_valid.mp hz)
      refine (prod_l1 univ (fun v => f (eval v z)) (fun v => g (eval v z)) hB
        (fun v _ => hf _ (hh v).1 (hh v).2) (fun v _ => hg _ (hh v).1 (hh v).2)).trans ?_
      rw [hcard]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hd _ (hh v).1 (hh v).2)
        (pow_nonneg hb _)
    _ = B^(2^(r+1)) * ∑ v : Vertex (r+1), ∑ z ∈ valid (r+1) H, a (eval v z).toNat := by
      rw [←mul_sum,sum_comm]
    _ ≤ B^(2^(r+1)) * ∑ _v : Vertex (r+1),
        ((4*(H:ℝ)+1)^(r+1)) * ∑ n ∈ range (H+1), a n :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ => vertex_price v H a ha)) (pow_nonneg hb _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hcard];push_cast;ring


def mangoldt (x : ℤ) : ℝ := ArithmeticFunction.vonMangoldt x.toNat
def theta (x : ℤ) : ℝ := if x.toNat.Prime then Real.log (x.toNat:ℝ) else 0
def centered (F W : ℤ → ℝ) (s : ℝ) (x : ℤ) : ℝ := (F x - W x)/s

/-- Signed change under replacing the entire von Mangoldt function by prime weights,
including an arbitrary common subtractand and common rescaling. The shift of every
vertex is counted, not merely the pure moment of the difference. -/
theorem prime_power_transfer (h : H ≤ 2*D*X) (hh : 1 ≤ H) (r : ℕ) (W : ℤ → ℝ)
    {s B : ℝ} (hs : 1 ≤ s) (hB : 1 ≤ B)
    (hf : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |centered mangoldt W s x| ≤ B)
    (hg : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |centered theta W s x| ≤ B) :
    |profileMoment D X r (support H (centered mangoldt W s)) -
      profileMoment D X r (support H (centered theta W s))| ≤
      B^(2^(r+1)) * (2:ℝ)^(r+1) * (4*(H:ℝ)+1)^(r+1) *
      ((((H.sqrt+1)*(Nat.log 2 H+1):ℕ):ℝ)*Real.log (H:ℝ)) / (X:ℝ)^(r+2) := by
  have ha (x : ℤ) (_ : 1 ≤ x) (_ : x ≤ (H:ℤ)) :
      |centered mangoldt W s x - centered theta W s x| ≤ |correction x.toNat| := by
    rw [centered,centered,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (zero_le_one.trans hs)]
    exact div_le_self (abs_nonneg _) hs
  exact (supported_l1 h r _ _ hB hf hg (fun n => |correction n|) (fun _ => abs_nonneg _) ha).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (correction_prefix_bound hh)
      (by have hb := zero_le_one.trans hB; positivity)) (by positivity))

end ReciprocalSums.Diophantine.PrimeProfile
