import Mathlib

/-!
Exact local point counts for the quadratic form in the five-prime problem.
The index set of the four linear forms may be restricted arbitrarily.
-/

open Finset
namespace AstraLocal

variable {E : Type*} [Field E]

def ray : Option E → E → E × E
  | none, t => (t, 0)
  | some r, t => (r*t, t)

def onLine : Option E → E × E → Prop
  | none, z => z.2 = 0
  | some r, z => z.1 = r * z.2

theorem ray_inj {i j : Option E} {s t : E} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ray i s = ray j t) : i = j ∧ s = t := by
  cases i <;> cases j <;> simp [ray, hs, Ne.symm ht] at h ⊢
  · exact h
  · obtain ⟨h,rfl⟩ := h
    exact ⟨mul_right_cancel₀ hs h,rfl⟩

theorem ray_ne_zero {s : E} (i : Option E) (hs : s ≠ 0) : ray i s ≠ 0 := by
  cases i <;> simp [ray, Prod.mk_eq_zero, hs]

theorem ray_onLine (i : Option E) (s : E) : onLine i (ray i s) := by
  cases i <;> rfl

theorem ray_of_onLine (i : Option E) (z : E × E) (hz : z ≠ 0) (h : onLine i z) :
    ∃ t : E, t ≠ 0 ∧ ray i t = z := by
  rcases z with ⟨x,y⟩
  cases i with
  | none =>
    change y = 0 at h
    subst y
    exact ⟨x,fun hx => hz (by rw [hx]; rfl),rfl⟩
  | some r =>
    change x = r*y at h
    subst x
    exact ⟨y,fun hy => hz (by rw [hy,mul_zero]; rfl),rfl⟩

section Count
variable [Fintype E] [DecidableEq E]

theorem projective_count {ι : Type*} (s : Finset ι) (d : ι → Option E)
    (hd : Function.Injective d) (T : Finset (E × E))
    (hT : ∀ z, z ∈ T ↔ z ≠ 0 ∧ ∃ i ∈ s, onLine (d i) z) :
    T.card = s.card * (Fintype.card E - 1) := by
  let U := (univ : Finset E).erase 0
  have hU (t : E) : t ∈ U ↔ t ≠ 0 := by simp [U]
  have hu : U.card = Fintype.card E - 1 := by
    simp [U]
  have hs : (s ×ˢ U).card = T.card := by
    apply card_bij (fun a _ => ray (d a.1) a.2)
    · rintro ⟨i,t⟩ h
      obtain ⟨hi,ht⟩ := mem_product.mp h
      exact (hT _).mpr ⟨ray_ne_zero (d i) ((hU t).mp ht),i,hi,ray_onLine _ _⟩
    · rintro ⟨i,t⟩ hi ⟨j,u⟩ hj he
      have hv := ray_inj ((hU t).mp (mem_product.mp hi).2)
        ((hU u).mp (mem_product.mp hj).2) he
      exact Prod.ext (hd hv.1) hv.2
    · intro z hz
      obtain ⟨hne,i,hi,hz'⟩ := (hT z).mp hz
      obtain ⟨t,ht,hzt⟩ := ray_of_onLine _ _ hne hz'
      exact ⟨(i,t),mem_product.mpr ⟨hi,(hU t).mpr ht⟩,hzt⟩
  rw [← hs,card_product,hu]

end Count

def Q (K : E) (z : E × E) : E :=
  -z.1^2 + (K-15)*z.1*z.2 - K*z.2^2

def delta (K : E) := (K-9)*(K-25)

def L (K : E) (i : Fin 4) (z : E × E) : E :=
  ![z.1, z.2, z.1-z.2, K*z.2-z.1] i

def direction (K : E) (i : Fin 4) : Option E :=
  ![some 0, none, some 1, some K] i

theorem direction_injective (K : E) (hK : K ≠ 0) (h1 : K ≠ 1) :
    Function.Injective (direction K) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [direction,hK,h1,Ne.symm hK,Ne.symm h1]

theorem linear_iff (K : E) (i : Fin 4) (z : E × E) :
    L K i z = 0 ↔ onLine (direction K i) z := by
  fin_cases i <;> simp [L,direction,onLine,sub_eq_zero,eq_comm]

theorem Q_ray (K : E) (i : Option E) (t : E) :
    Q K (ray i t) = Q K (ray i 1) * t^2 := by
  cases i <;> simp only [ray,Q] <;> ring

theorem Q_avoid (K : E) (hK : K ≠ 0) (h2 : (2 : E) ≠ 0) (i : Fin 4) :
    Q K (ray (direction K i) 1) ≠ 0 := by
  have h16 : (16 : E) ≠ 0 := by
    rw [show (16:E) = 2^4 by ring]
    exact pow_ne_zero 4 h2
  fin_cases i
  · simpa [Q,ray,direction] using hK
  · simp [Q,ray,direction]
  · change -(1*1:E)^2+(K-15)*(1*1)*1-K*1^2 ≠ 0
    convert neg_ne_zero.mpr h16 using 1
    ring
  · change -(K*1)^2+(K-15)*(K*1)*1-K*1^2 ≠ 0
    convert mul_ne_zero (neg_ne_zero.mpr h16) hK using 1
    ring

theorem Q_ne_of_linear (K : E) (hK : K ≠ 0) (h2 : (2:E) ≠ 0)
    (i : Fin 4) (z : E × E) (hz : z ≠ 0) (hl : L K i z = 0) :
    Q K z ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := ray_of_onLine _ _ hz ((linear_iff K i z).mp hl)
  rw [Q_ray]
  exact mul_ne_zero (Q_avoid K hK h2 i) (pow_ne_zero 2 ht)


theorem Q_discr (K r : E) :
    (2*r-(K-15))^2 - delta K = -4 * Q K (r,1) := by
  unfold Q delta
  dsimp
  ring

theorem Q_zero_iff (K r : E) (h2 : (2:E) ≠ 0) :
    Q K (r,1) = 0 ↔ (2*r-(K-15))^2 = delta K := by
  have h4 : (4:E) ≠ 0 := by
    rw [show (4:E) = 2^2 by ring]
    exact pow_ne_zero 2 h2
  conv_rhs => rw [← sub_eq_zero, Q_discr, mul_eq_zero, or_iff_right (neg_ne_zero.mpr h4)]

variable [Fintype E] [DecidableEq E]

def slopes (K : E) := univ.filter fun r : E => Q K (r,1) = 0

theorem slopes_two (K : E) (h2 : (2:E) ≠ 0) (hD : delta K ≠ 0)
    (hs : IsSquare (delta K)) :
    (slopes K).card = 2 := by
  obtain ⟨d,hd⟩ := (isSquare_iff_exists_sq _).mp hs
  let a := (d + (K-15))/2
  let b := (-d + (K-15))/2
  have ha : 2*a-(K-15) = d := by
    dsimp [a]
    field_simp
    ring
  have hb : 2*b-(K-15) = -d := by
    dsimp [b]
    field_simp
    ring
  have hab : a ≠ b := by
    intro h
    have hz : 2*d = 0 := by linear_combination -ha + hb + 2*h
    have hd0 := (mul_eq_zero.mp hz).resolve_left h2
    exact hD (by rw [hd,hd0]; simp)
  have he : slopes K = {a,b} := by
    ext r
    simp only [slopes,mem_filter,mem_univ,true_and,Q_zero_iff K r h2,hd,
      sq_eq_sq_iff_eq_or_eq_neg,mem_insert,mem_singleton]
    constructor
    · rintro (h|h)
      · exact Or.inl (mul_left_cancel₀ h2 (by linear_combination h - ha))
      · exact Or.inr (mul_left_cancel₀ h2 (by linear_combination h - hb))
    · rintro (rfl|rfl)
      · exact Or.inl ha
      · exact Or.inr hb
  rw [he,card_pair hab]

theorem slopes_none (K : E) (h2 : (2:E) ≠ 0) (hs : ¬ IsSquare (delta K)) :
    (slopes K).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro r hr
  exact hs ((isSquare_iff_exists_sq _).mpr
    ⟨_,((Q_zero_iff K r h2).mp (mem_filter.mp hr).2).symm⟩)

def normZero (K : E) := univ.filter fun z : E × E => Q K z = 0
def normUnit (K : E) := univ.filter fun z : E × E => Q K z ≠ 0
def lineBad (K : E) (s : Finset (Fin 4)) :=
  univ.filter fun z : E × E => Q K z ≠ 0 ∧ ∃ i ∈ s, L K i z = 0
def semiBad (K : E) (s : Finset (Fin 4)) :=
  univ.filter fun z : E × E => Q K z = 0 ∨ ∃ i ∈ s, L K i z = 0

theorem count_normZero (K : E) :
    (normZero K).card = 1 + (slopes K).card * (Fintype.card E - 1) := by
  have hz : (0 : E × E) ∈ normZero K := mem_filter.mpr ⟨mem_univ _,by simp [Q]⟩
  have he : ((normZero K).erase 0).card =
      (slopes K).card * (Fintype.card E - 1) := by
    apply projective_count (slopes K) some (by intro x y h; exact Option.some.inj h)
    intro z
    simp only [mem_erase,normZero,mem_filter,mem_univ,true_and,slopes,onLine]
    constructor
    · rintro ⟨hne,hq⟩
      have hy : z.2 ≠ 0 := by
        intro hy
        have hx : z.1 = 0 := by simpa [Q,hy] using hq
        exact hne (Prod.ext hx hy)
      let r := z.1 / z.2
      have hr : z.1 = r*z.2 := (div_mul_cancel₀ z.1 hy).symm
      have he : ray (some r) z.2 = z := Prod.ext hr.symm rfl
      have hq' : Q K (ray (some r) z.2) = 0 := by rw [he,hq]
      rw [Q_ray] at hq'
      have hq1 := (mul_eq_zero.mp hq').resolve_right (pow_ne_zero _ hy)
      exact ⟨hne,r,by simpa [ray] using hq1,hr⟩
    · rintro ⟨hne,r,hq,hr⟩
      have he : ray (some r) z.2 = z := Prod.ext hr.symm rfl
      have hq1 : Q K (ray (some r) 1) = 0 := by simpa [ray] using hq
      exact ⟨hne,by rw [← he,Q_ray,hq1,zero_mul]⟩
  rw [card_erase_of_mem hz] at he
  have hp := card_pos.mpr (show (normZero K).Nonempty from ⟨0,hz⟩)
  omega

theorem count_lineBad (K : E) (h2 : (2:E) ≠ 0) (hK : K ≠ 0) (h1 : K ≠ 1)
    (s : Finset (Fin 4)) :
    (lineBad K s).card = s.card * (Fintype.card E - 1) := by
  apply projective_count s (direction K) (direction_injective K hK h1)
  intro z
  simp only [lineBad,mem_filter,mem_univ,true_and,← linear_iff]
  constructor
  · rintro ⟨hq,h⟩
    exact ⟨fun hz => hq (by simp [hz,Q]),h⟩
  · rintro ⟨hz,i,hi,h⟩
    exact ⟨Q_ne_of_linear K hK h2 i z hz h,i,hi,h⟩

theorem count_semiBad (K : E) (h2 : (2:E) ≠ 0) (hK : K ≠ 0) (h1 : K ≠ 1)
    (s : Finset (Fin 4)) :
    (semiBad K s).card = 1 + (s.card + (slopes K).card)*(Fintype.card E - 1) := by
  have he : semiBad K s = normZero K ∪ lineBad K s := by
    ext z
    simp only [semiBad,normZero,lineBad,mem_filter,mem_union,mem_univ,true_and]
    tauto
  have hd : Disjoint (normZero K) (lineBad K s) := by
    apply disjoint_left.mpr
    intro z hz hb
    exact (mem_filter.mp hb).2.1 (mem_filter.mp hz).2
  rw [he,card_union_of_disjoint hd,count_normZero,count_lineBad K h2 hK h1]
  ring

theorem card_unit_add_zero (K : E) :
    (normUnit K).card + (normZero K).card = Fintype.card E ^ 2 := by
  rw [add_comm, pow_two, ← Fintype.card_prod, ← card_univ]
  exact card_filter_add_card_filter_not (fun z => Q K z = 0)

omit [Fintype E] [DecidableEq E] in
/-- Removing old factors which are units does not change either bad set. -/
theorem clear_old_factors (K : E) (s : Finset (Fin 4)) (z : E × E)
    (c : E) (C : Fin 4 → E) (hc : c ≠ 0) (hC : ∀ i, C i ≠ 0) :
    (Q K z / c = 0 ↔ Q K z = 0) ∧
    ((∃ i ∈ s, L K i z / C i = 0) ↔ ∃ i ∈ s, L K i z = 0) := by
  simp [div_eq_zero_iff, hc, hC]

section RationalPrime

variable (p : ℕ) [Fact p.Prime] (K : ℤ)

def discZ := (K-9)*(K-25)

theorem good_prime_data (h : ¬(p : ℤ) ∣ 2 * K * (K-1) * discZ K) :
    (2 : ZMod p) ≠ 0 ∧ (K : ZMod p) ≠ 0 ∧ (K : ZMod p) ≠ 1 ∧
    delta (K : ZMod p) ≠ 0 := by
  have h' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one,
    mul_ne_zero_iff, sub_ne_zero] at h'
  exact ⟨h'.1.1.1,h'.1.1.2,h'.1.2,by simpa [discZ,delta] using h'.2⟩

theorem slope_count_char (h : ¬(p : ℤ) ∣ 2 * K * (K-1) * discZ K) :
    ((slopes (K : ZMod p)).card : ℝ) = 1 + (legendreSym p (discZ K) : ℝ) := by
  obtain ⟨h2,_,_,hD⟩ := good_prime_data p K h
  have he : (discZ K : ZMod p) = delta (K : ZMod p) := by simp [discZ,delta]
  have h0 : (discZ K : ZMod p) ≠ 0 := he ▸ hD
  by_cases hs : IsSquare (delta (K : ZMod p))
  · have hl := (legendreSym.eq_one_iff p h0).mpr (he.symm ▸ hs)
    rw [slopes_two _ h2 hD hs,hl]
    norm_num
  · have hl := (legendreSym.eq_neg_one_iff p (a := discZ K)).mpr (by rw [he]; exact hs)
    rw [slopes_none _ h2 hs,hl]
    norm_num

theorem unit_count_char (h : ¬(p : ℤ) ∣ 2 * K * (K-1) * discZ K) :
    ((normUnit (K : ZMod p)).card : ℝ) =
      ((p:ℝ)-1) * ((p:ℝ) - (legendreSym p (discZ K) : ℝ)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have he := card_unit_add_zero (K : ZMod p)
  rw [count_normZero, ZMod.card] at he
  have h' := congrArg (fun n : ℕ => (n:ℝ)) he
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_sub hp.le,Nat.cast_one,Nat.cast_pow,slope_count_char p K h] at h'
  linear_combination h'

/-- Exact bad fraction among unit norm classes and the full-plane count for semiprimes. -/
theorem prime_local_densities (h : ¬(p : ℤ) ∣ 2 * K * (K-1) * discZ K)
    (s : Finset (Fin 4)) :
    ((lineBad (K : ZMod p) s).card : ℝ) / (normUnit (K : ZMod p)).card =
      (s.card : ℝ) / ((p:ℝ) - (legendreSym p (discZ K) : ℝ)) ∧
    ((semiBad (K : ZMod p) s).card : ℝ) =
      1 + ((s.card:ℝ) + 1 + (legendreSym p (discZ K) : ℝ))*((p:ℝ)-1) := by
  obtain ⟨h2,hK,h1,_⟩ := good_prime_data p K h
  have hp := (Fact.out : p.Prime).one_lt
  have hpr : (1:ℝ) < p := by exact_mod_cast hp
  have hpn : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpr)
  constructor
  · rw [count_lineBad _ h2 hK h1,ZMod.card,Nat.cast_mul,Nat.cast_sub hp.le,
      Nat.cast_one,unit_count_char p K h,mul_comm (s.card : ℝ)]
    exact mul_div_mul_left _ _ hpn
  · rw [count_semiBad _ h2 hK h1,ZMod.card,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_add,Nat.cast_sub hp.le,Nat.cast_one,slope_count_char p K h]
    ring

theorem four_prime_density (h : ¬(p : ℤ) ∣ 2 * K * (K-1) * discZ K) :
    ((lineBad (K : ZMod p) univ).card : ℝ) / (normUnit (K : ZMod p)).card =
      4 / ((p:ℝ) - (legendreSym p (discZ K) : ℝ)) := by
  simpa using (prime_local_densities p K h univ).1

end RationalPrime
end AstraLocal

#check AstraLocal.prime_local_densities
#check AstraLocal.four_prime_density
#print axioms AstraLocal.projective_count
#print axioms AstraLocal.slopes_two
#print axioms AstraLocal.slopes_none
#print axioms AstraLocal.count_normZero
#print axioms AstraLocal.count_lineBad
#print axioms AstraLocal.count_semiBad
#print axioms AstraLocal.clear_old_factors
#print axioms AstraLocal.unit_count_char
#print axioms AstraLocal.prime_local_densities
#print axioms AstraLocal.four_prime_density
