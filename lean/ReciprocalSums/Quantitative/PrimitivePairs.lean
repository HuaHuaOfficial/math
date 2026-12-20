import ReciprocalSums.Quantitative.Conditions
import Mathlib.Algebra.BigOperators.Associated
import ReciprocalSums.SimultaneousPrimes.CrossArc

/-! Adapt the open subrectangle of CrossArc to a pointwise implication.
One fixed smaller window works for arbitrarily many points and scales. -/
namespace ReciprocalSums.Quantitative
open ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {k L : ℕ} {D F : Frame k}

lemma primitive {x y : ℤ} {q : Slot k → ℕ} (h : Admissible D)
    (hc : Coordinates D.forms) (hxy : InClass D x y)
    (hq : PrimeValues D x y q) (hl : ∀ j, hurdle D < q j) : Int.gcd x y = 1 := by
  rw [Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have dx := Int.natCast_dvd.mpr hx
  have dy := Int.natCast_dvd.mpr hy
  have hout : p ∉ D.S := by
    intro hs
    have hd := Int.natCast_dvd_natCast.mpr ((h.support p).mp hs).2
    exact h.primitive p hs ⟨by simpa using dvd_sub dx (hd.trans hxy.1),
      by simpa using dvd_sub dy (hd.trans hxy.2)⟩
  obtain ⟨i,_,hi,hi',-⟩ := hc
  have hx' : x = (G D (some i):ℤ) * q (some i) := by
    simpa [V,hi,hi'] using (hq (some i)).2
  have hd : p ∣ G D (some i) * q (some i) := by
    rw [hx',← Nat.cast_mul] at dx
    exact Int.natCast_dvd_natCast.mp dx
  rcases hp.dvd_mul.mp hd with hd|hd
  · obtain ⟨a,ha,had⟩ := (hp.prime.dvd_finsetProd_iff (fun a => a ^ D.powers a (some i))).mp (show p ∣ ∏ a ∈ D.S, a ^ D.powers a (some i) from hd)
    exact hout (((Nat.prime_dvd_prime_iff_eq hp ((h.support a).mp ha).1).mp
      (hp.dvd_of_dvd_pow had)) ▸ ha)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (hq (some i)).1).mp hd
    exact h.no_common hp (he.symm ▸ hl (some i)) (hq none).1 (hq none).2 dx dy
private theorem margin {a b e x : ℚ} (ha : a < x) (hb : x < b) (he : 0 < e) :
    ∃ l r, a < l ∧ l < r ∧ r < b ∧ x-e < l ∧ r < x+e := by
  obtain ⟨l,h₀,h₁⟩ := exists_between
    (show max a (x-e) < x from max_lt_iff.mpr ⟨ha,sub_lt_self _ he⟩)
  obtain ⟨r,h₂,h₃⟩ := exists_between
    (show x < min b (x+e) from lt_min hb (lt_add_of_pos_right _ he))
  exact ⟨l,r,(max_lt_iff.mp h₀).1,h₁.trans h₂,(lt_min_iff.mp h₃).1,
    (max_lt_iff.mp h₀).2,(lt_min_iff.mp h₃).2⟩

/-- A positive rational rectangle contains a smaller positive rational
rectangle disjoint from any given pricing ray. -/
private theorem off_window {u₀ u₁ v₀ v₁ A C : ℚ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hA : 0 < A) (hC : 0 < C) :
    ∃ l r s t : ℚ, (u₀ < l ∧ l < r ∧ r < u₁) ∧ (v₀ < s ∧ s < t ∧ t < v₁) ∧
      ∀ B X Y : ℚ, 0 < B → l*B < X → X < r*B → s*B < Y → Y < t*B → X*A ≠ Y*C := by
  obtain ⟨y,hy₀,hy₁⟩ := exists_between hv
  have hx : ∃ x : ℚ, u₀ < x ∧ x < u₁ ∧ x*A ≠ y*C := by
    by_contra! bad
    obtain ⟨a,ha,hb⟩ := exists_between hu
    obtain ⟨b,hc,hd⟩ := exists_between ha
    exact (ne_of_lt hd) (mul_right_cancel₀ hA.ne'
      ((bad b hc (hd.trans hb)).trans (bad a ha hb).symm))
  obtain ⟨x,hx₀,hx₁,hn⟩ := hx
  let e := |x*A-y*C| / (A+C)
  have hg := add_pos hA hC
  have he : 0 < e := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) hg
  have heq : e * (A+C) = |x*A-y*C| := div_mul_cancel₀ _ hg.ne'
  obtain ⟨l,r,hl,hr,hr',h₁,h₂⟩ := margin hx₀ hx₁ he
  obtain ⟨s,t,hs,ht,ht',h₃,h₄⟩ := margin hy₀ hy₁ he
  refine ⟨l,r,s,t,⟨hl,hr,hr'⟩,⟨hs,ht,ht'⟩,?_⟩
  intro B X Y hB hlB hrB hsB htB hxy
  have h₅ : |x*B-X| < e*B := by
    apply abs_lt.mpr
    constructor
    · linarith only [hrB.trans (mul_lt_mul_of_pos_right h₂ hB)]
    · linarith only [(mul_lt_mul_of_pos_right h₁ hB).trans hlB]
  have h₆ : |Y-y*B| < e*B := by
    apply abs_lt.mpr
    constructor
    · linarith only [(mul_lt_mul_of_pos_right h₃ hB).trans hsB]
    · linarith only [htB.trans (mul_lt_mul_of_pos_right h₄ hB)]
  have hvv : |x*A-y*C| * B < |x*A-y*C| * B := by
    calc
      _ = |(x*A-y*C)*B| := by rw [abs_mul,abs_of_pos hB]
      _ = |(x*B-X)*A + (Y-y*B)*C| := by
        rw [show (x*B-X)*A + (Y-y*B)*C = (x*A-y*C)*B by linear_combination -hxy]
      _ ≤ |(x*B-X)*A| + |(Y-y*B)*C| := abs_add_le _ _
      _ = |x*B-X| * A + |Y-y*B| * C := by rw [abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hC]
      _ < e*B*A + e*B*C := add_lt_add
        (mul_lt_mul_of_pos_right h₅ hA) (mul_lt_mul_of_pos_right h₆ hC)
      _ = _ := by rw [← heq]; ring
  exact (lt_irrefl _ hvv)

theorem inner (h : Admissible D) (hc : Coordinates D.forms) :
    ∃ F : Frame k, F.forms = D.forms ∧ Admissible F ∧
      D.u₀ < F.u₀ ∧ D.v₀ < F.v₀ ∧ F.u₁ < D.u₁ ∧ F.v₁ < D.v₁ ∧
      ∀ (B : ℕ), 0 < B → ∀ (a : ℤ × ℤ), Raw F (hurdle D) B a →
      ∀ H, InBox D H a.1 a.2 → Good D H a := by
  obtain ⟨i,j,hi,hi',hj,hj'⟩ := hc
  obtain ⟨u₀,u₁,v₀,v₁,⟨hu,hu',hu''⟩,⟨hv,hv',hv''⟩,hoff⟩ :=
    off_window h.area.2.1 h.area.2.2.2
      (show 0 < (G D (some j) : ℚ) by exact_mod_cast h.G_pos (some j))
      (show 0 < (G D (some i) : ℚ) by exact_mod_cast h.G_pos (some i))
  let F : Frame k := {D with u₀ := u₀, u₁ := u₁, v₀ := v₀, v₁ := v₁}
  have hF : Admissible F := by
    refine ⟨h.regular,⟨h.area.1.trans hu,hu',(h.area.2.2.1).trans hv,hv'⟩,
      ?_,h.modulus,h.support,h.primitive,h.fixed,h.outside⟩
    intro x y hx hx' hy hy'
    exact h.closure x y
      (le_trans (show (D.u₀:ℝ) ≤ (u₀:ℝ) by exact_mod_cast hu.le) hx)
      (le_trans hx' (show (u₁:ℝ) ≤ (D.u₁:ℝ) by exact_mod_cast hu''.le))
      (le_trans (show (D.v₀:ℝ) ≤ (v₀:ℝ) by exact_mod_cast hv.le) hy)
      (le_trans hy' (show (v₁:ℝ) ≤ (D.v₁:ℝ) by exact_mod_cast hv''.le))
  refine ⟨F,rfl,hF,hu,hv,hu'',hv'',?_⟩
  rintro B hB ⟨x,y⟩ ⟨hxy,⟨hx,hx'⟩,⟨hy,hy'⟩,hl,hq⟩ H hbox
  have hBr : (0:ℚ) < (B:ℚ) := by exact_mod_cast hB
  have ht : ∃ p : ℕ, p.Prime ∧ hurdle D < p ∧
      V D.forms x y none = (G D none : ℤ)*p := by
    rcases hq with hq | ⟨p,hp,hbig,hpx,hpy⟩
    · exact hq
    · have hn : (x:ℚ) * (G D (some j):ℚ) ≠ (y:ℚ) * (G D (some i):ℚ) :=
        hoff B x y hBr hx hx' hy hy'
      have hh : V D.forms x y (some i) * (G D (some j):ℤ) ≠
          V D.forms x y (some j) * (G D (some i):ℤ) := by
        simp only [V,Int.cast_id,hi,hi',hj,hj',one_mul,zero_mul,add_zero,zero_add]
        exact_mod_cast hn
      choose q hq using hl
      exact (h.no_scalar hp hbig (q:=q)
        (fun a => (hq a).1) (fun a => (hq a).2.2) hh hpx hpy).elim
  have hall : ∀ a, ∃ p : ℕ, p.Prime ∧ hurdle D < p ∧
      V D.forms x y a = (G D a : ℤ)*p := by
    rintro (_|a)
    · exact ht
    · exact hl a
  choose q hq using hall
  have hvq : PrimeValues D x y q := fun a => ⟨(hq a).1,(hq a).2.2⟩
  have hbq := fun a => (hq a).2.1
  refine ⟨hbox,hxy,primitive h ⟨i,j,hi,hi',hj,hj'⟩ hxy hvq hbq,
    q,hvq,h.injective (fun a => (hq a).1) hbq (fun a => (hq a).2.2),?_⟩
  intro a ha
  exact (not_le.mpr ((hurdle_mod D).trans_lt (hbq a)))
    (Nat.le_of_dvd h.modulus ((h.support _).mp ha).2)
end ReciprocalSums.Quantitative
