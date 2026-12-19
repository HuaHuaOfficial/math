import ReciprocalSums.TraceDivisibility.Fixed

/-! The 2-primary obstruction in concrete coordinates, over any field
of characteristic zero. The exceptional classes include the point at
infinity and every rational branch point, so no inverse of zero occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ReciprocalSums.TraceDivisibility
open WeierstrassCurve ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover
variable {k : Type*} [Field k] [CharZero k] {m a b : k}

def Branch (m a b : k) : Prop :=
  (IsSquare a ∧ IsSquare b) ∨
  (IsSquare (m/a) ∧ IsSquare ((-1)/b)) ∨
  (IsSquare a ∧ IsSquare ((1-m)/b)) ∨
  (IsSquare (m/a) ∧ IsSquare ((m-1)/b))

lemma Branch.cover (h : Branch m a b) (hn : m≠0) (hl : m≠1)
    (ha : a≠0) (hb : b≠0) : Cover m a b := by
  apply (cover_iff_kummer ha hb hn hl).mpr
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr ⟨m,0,hn,hl,by ring,h⟩))

variable [DecidableEq k]

lemma two_branch (P : Points m) (ht : (2:ℕ) • P=0) :
    P=0 ∨ pair P=(m,-1) ∨ pair P=(1,1-m) ∨ pair P=(m,m-1) := by
  cases P with
  | zero => exact .inl rfl
  | some x y h =>
    rw [two_smul] at ht
    have he := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := by linear_combination he.2/2
    have hx : x=0 ∨ x=1 ∨ x=m := by
      simpa [hy,mul_eq_zero,sub_eq_zero,or_assoc] using (equation.mp h.1).symm
    right
    by_cases h₀ : x=0
    · left; simp [adjusted,h₀]
    right
    by_cases h₁ : x=1
    · left; simp [adjusted,h₁]
    right
    rw [pair_some,adjusted,adjusted,ite_eq_right h₀,ite_eq_right (sub_ne_zero.mpr h₁)]
    rw [(hx.resolve_left h₀).resolve_left h₁]

lemma branch_of_two (P : Points m) (ht : (2:ℕ) • P=0) (h : Represents P a b) :
    Branch m a b := by
  unfold Represents at h
  rcases two_branch P ht with rfl|ht|ht|ht
  · exact .inl (by simpa only [pair_zero,one_div_square] using h)
  · exact .inr (.inl (by rw [ht] at h;exact h))
  · exact .inr (.inr (.inl (by simp only [ht,one_div_square] at h;exact h)))
  · exact .inr (.inr (.inr (by rw [ht] at h;exact h)))

lemma primary_two (hn : m≠0) (hl : m≠1)
    (hs : ¬IsSquare m) (ht : ¬IsSquare (1-m))
    {P : Points m} {n : ℕ} (h : (2:ℕ)^n • P=0) : (2:ℕ) • P=0 := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul] at h
    simp [h]
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    rcases n with _|n
    · simpa using h
    apply ih
    let T := (2:ℕ)^(n+1) • P
    have hd : T ∈ doubled m := ⟨(2:ℕ)^n • P,by unfold T; rw [pow_succ',mul_smul];rfl⟩
    obtain ⟨ha,hb⟩ := (doubled_iff hn hl T).mp hd
    rcases two_branch T h with h'|h'|h'|h'
    · exact h'
    · exact (hs (by rw [h'] at ha; exact ha)).elim
    · exact (ht (by rw [h'] at hb; exact hb)).elim
    · exact (hs (by rw [h'] at ha; exact ha)).elim

lemma represents_of_mod (hn : m≠0) (hl : m≠1)
    {P Q : Points m} (he : (P : ModTwo m)=(Q : ModTwo m)) (h : Represents P a b) :
    Represents Q a b := by
  obtain ⟨hx,hy⟩ := (mod_eq hn hl Q P).mp he.symm
  obtain ⟨hs,ht⟩ := pair_ne hn hl P
  exact ⟨by simpa only [div_mul_div_cancel₀ hs] using hx.mul h.1,
    by simpa only [div_mul_div_cancel₀ ht] using hy.mul h.2⟩

end ReciprocalSums.TraceDivisibility
