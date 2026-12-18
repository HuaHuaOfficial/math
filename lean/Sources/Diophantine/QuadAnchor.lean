import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four entries with distinct 2-adic valuations can always create a mixed anchor.
    The actual sum and the actual reciprocal sum are preserved separately. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DotsLift
noncomputable section

abbrev v := padicValRat 2
structure Four (S R a b c d : ℚ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  sum : a + b + c + d = S
  inv : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ = R

structure Spread (S R a b c d : ℚ) : Prop extends Four S R a b c d where
  ab : v a < v b
  bc : v b < v c
  cd : v c < v d


variable {S R a b c d : ℚ}

def muler (a b c : ℚ) : ℚ := (a+b+c) / (a⁻¹ + b⁻¹ + c⁻¹)

theorem muler_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < muler a b c := by unfold muler; positivity

theorem muler_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    muler a b c * (a⁻¹+b⁻¹+c⁻¹) = a+b+c :=
  div_mul_cancel₀ _ (by positivity)

theorem muler_v (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : v a < v b) (hbc : v b < v c) : v (muler a b c) = v a + v c := by
  have h₁ : v (a+b) = v a := padicValRat.add_eq_of_lt (by positivity) ha.ne' hb.ne' hab
  have h₂ : v (a+b+c) = v a :=
    (padicValRat.add_eq_of_lt (by positivity) (by positivity) hc.ne'
      (show v (a+b) < v c by omega)).trans h₁
  have hi (x : ℚ) : v x⁻¹ = -v x := padicValRat.inv _
  have h₃ : v (b⁻¹+a⁻¹) = -v b :=
    (padicValRat.add_eq_of_lt (by positivity) (by positivity) (by positivity)
      (show v b⁻¹ < v a⁻¹ by rw [hi, hi]; omega)).trans (hi b)
  have h₄ : v (a⁻¹+b⁻¹+c⁻¹) = -v c := by
    rw [add_comm _ (c⁻¹), add_comm (a⁻¹)]
    exact (padicValRat.add_eq_of_lt (by positivity) (by positivity) (by positivity)
      (show v c⁻¹ < v (b⁻¹+a⁻¹) by rw [hi, h₃]; omega)).trans (hi c)
  have hd : v (muler a b c) = v (a+b+c) - v (a⁻¹+b⁻¹+c⁻¹) :=
    padicValRat.div (by positivity) (by positivity)
  rw [hd, h₂, h₄, sub_neg_eq_add]

theorem Four.reflect (h : Four S R a b c d) :
    let m := muler a b c
    Four S R (m/c) (m/b) (m/a) d := by
  obtain ⟨ha,hb,hc,hd,hS,hR⟩ := h
  let m := muler a b c
  have hm : 0 < m := muler_pos ha hb hc
  have he : m * (a⁻¹+b⁻¹+c⁻¹) = a+b+c := muler_eq ha hb hc
  change Four S R (m/c) (m/b) (m/a) d
  refine ⟨by positivity, by positivity, by positivity, hd, ?_, ?_⟩
  · simp only [div_eq_mul_inv, mul_add] at he ⊢
    linarith
  · rw [inv_div, inv_div, inv_div, ← add_div, ← add_div, add_right_comm c b, add_comm c a,
        add_right_comm a c, ← he, mul_div_cancel_left₀ _ hm.ne']
    exact hR

theorem Four.cd_swap (h : Four S R a b c d) : Four S R a b d c :=
  ⟨h.ha,h.hb,h.hd,h.hc, (add_right_comm _ d c).trans h.sum,
    (add_right_comm _ d⁻¹ c⁻¹).trans h.inv⟩

theorem Four.rotate (h : Four S R a b c d) : Four S R b c d a :=
  ⟨h.hb,h.hc,h.hd,h.ha, by linarith [h.sum], by linarith [h.inv]⟩

theorem Four.flip (h : Four S R a b c d) : Four S R d c b a :=
  ⟨h.hd,h.hc,h.hb,h.ha, by linarith [h.sum], by linarith [h.inv]⟩

abbrev Start := ℚ × ℚ × ℚ × ℚ
inductive Route (u : Start) : ℚ → ℚ → ℚ → ℚ → Prop where
  | init : Route u u.1 u.2.1 u.2.2.1 u.2.2.2
  | rotate {a b c d : ℚ} : Route u a b c d → Route u b c d a
  | swap {a b c d : ℚ} : Route u a b c d → Route u a b d c
  | middle {a b c d : ℚ} : Route u a b c d → Route u a c b d
  | put {a b c d : ℚ} : Route u a b c d → Route u a d b c
  | pivot {a b c d : ℚ} : Route u a b c d → Route u b d a c
  | turn {a b c d : ℚ} : Route u a b c d →
      Route u (muler a b c/c) (muler a b c/b) (muler a b c/a) d

variable {u : Start}

theorem Route.valid (h : Four S R u.1 u.2.1 u.2.2.1 u.2.2.2) (r : Route u a b c d) :
    Four S R a b c d := by
  induction r with
  | init => exact h
  | rotate _ k => exact k.rotate
  | swap _ k => exact k.cd_swap
  | middle _ k => exact ⟨k.ha,k.hc,k.hb,k.hd,by linarith [k.sum],by linarith [k.inv]⟩
  | put _ k => exact ⟨k.ha,k.hd,k.hb,k.hc,by linarith [k.sum],by linarith [k.inv]⟩
  | pivot _ k => exact ⟨k.hb,k.hd,k.ha,k.hc,by linarith [k.sum],by linarith [k.inv]⟩
  | turn _ k => exact k.reflect

theorem Four.ends (h : Four S R a b c d) (hab : v a < v b) (hbc : v b < v c) :
    ∃ x y z, Four S R x y z d ∧ v x = v a ∧ v y = v a + v c - v b ∧ v z = v c ∧
      y = muler a b c / b ∧ (Route u a b c d → Route u x y z d) := by
  refine ⟨muler a b c/c, muler a b c/b, muler a b c/a, h.reflect, ?_, ?_, ?_, rfl, Route.turn⟩
  all_goals
    have hm := muler_pos h.ha h.hb h.hc
    have hx (t : ℚ) (ht : 0 < t) : v (muler a b c / t) = v a + v c - v t :=
      (padicValRat.div hm.ne' ht.ne').trans (congrArg (fun z : ℤ => z - v t) (muler_v h.ha h.hb h.hc hab hbc))
  · rw [hx _ h.hc]; omega
  · exact hx _ h.hb
  · rw [hx _ h.ha]; omega

def Anchor (S R : ℚ) (u : Start) : Prop :=
  ∃ a b c d : ℚ, Four S R a b c d ∧ Route u a b c d ∧ v a = v b ∧ a ≠ b ∧ v b ≠ v c ∧ v b ≠ v d ∧ v c < v d

def Gaps (S R : ℚ) (u : Start) (p q r : ℤ) : Prop :=
  ∃ a b c d, Spread S R a b c d ∧ Route u a b c d ∧ v b - v a = p ∧ v c - v b = q ∧ v d - v c = r

variable {p q r : ℤ}

theorem Gaps.pos (h : Gaps S R u p q r) : 0 < p ∧ 0 < q ∧ 0 < r := by
  obtain ⟨a,b,c,d,⟨_,h₁,h₂,h₃⟩,tr,hx,hy,hz⟩ := h
  omega

theorem Gaps.left (h : Gaps S R u p q r) : Gaps S R u q p r := by
  obtain ⟨a,b,c,d,⟨f,h₁,h₂,h₃⟩,tr,hx,hy,hz⟩ := h
  obtain ⟨x,y,z,g,g₁,g₂,g₃,_,move⟩ := f.ends (u := u) h₁ h₂
  exact ⟨x,y,z,d,⟨g, by omega, by omega, by omega⟩, move tr, by omega, by omega, by omega⟩

theorem Gaps.right (h : Gaps S R u p q r) : Gaps S R u p r q := by
  obtain ⟨a,b,c,d,⟨f,h₁,h₂,h₃⟩,tr,hx,hy,hz⟩ := h
  obtain ⟨x,y,z,g,g₁,g₂,g₃,_,move⟩ := f.rotate.ends (u := u) h₂ h₃
  exact ⟨a,x,y,z,⟨g.rotate.rotate.rotate, by omega, by omega, by omega⟩,
    (move tr.rotate).rotate.rotate.rotate,
    by omega, by omega, by omega⟩

theorem Gaps.lower (h : Gaps S R u p q r) (hpr : p < r) : Gaps S R u (r-p) (p+q) p := by
  obtain ⟨a,b,c,d,⟨f,h₁,h₂,h₃⟩,tr,hx,hy,hz⟩ := h
  obtain ⟨x,y,z,g,g₁,g₂,g₃,_,move⟩ := f.cd_swap.ends (u := u) h₁ (h₂.trans h₃)
  have k : Four S R x c y z := ⟨g.ha,g.hd,g.hb,g.hc, by linarith [g.sum], by linarith [g.inv]⟩
  have L : Gaps S R u (p+q) (r-p) p :=
    ⟨x,c,y,z,⟨k, by omega, by omega, by omega⟩, (move tr.swap).put, by omega, by omega, by omega⟩
  exact L.left

theorem Gaps.emerge (h : Gaps S R u p q p) : Anchor S R u := by
  obtain ⟨a,b,c,d,⟨f,h₁,h₂,h₃⟩,tr,hx,hy,hz⟩ := h
  obtain ⟨x,y,z,g,g₁,g₂,g₃,hg,move⟩ := f.cd_swap.ends (u := u) h₁ (h₂.trans h₃)
  obtain ⟨x',y',z',k,k₁,k₂,k₃,hk,move'⟩ :=
    (show Four S R a c d b from ⟨f.ha,f.hc,f.hd,f.hb,
      by linarith [f.sum], by linarith [f.inv]⟩).ends (u := u) (h₁.trans h₂) h₃
  by_contra hn
  have hyc : y = c := by
    by_contra ne
    exact hn ⟨y,c,x,z,⟨g.hb,g.hd,g.ha,g.hc,by linarith [g.sum],by linarith [g.inv]⟩,
      (move tr.swap).pivot, by omega,ne,by omega,by omega,by omega⟩
  have hyb : y' = b := by
    by_contra ne
    exact hn ⟨y',b,x',z',⟨k.hb,k.hd,k.ha,k.hc,by linarith [k.sum],by linarith [k.inv]⟩,
      (move' tr.middle.swap).pivot, by omega,ne,by omega,by omega,by omega⟩
  have e := muler_eq f.ha f.hb f.hd
  have e' := muler_eq f.ha f.hc f.hd
  have mc := (div_eq_iff f.hb.ne').mp (hg.symm.trans hyc)
  have mb := (div_eq_iff f.hc.ne').mp (hk.symm.trans hyb)
  rw [mc, mul_add, mul_add, mul_assoc c b b⁻¹, mul_inv_cancel₀ f.hb.ne', mul_one, mul_comm c b] at e
  rw [mb, mul_add, mul_add, mul_assoc b c c⁻¹, mul_inv_cancel₀ f.hc.ne', mul_one] at e'
  have hb : b = c := by linarith
  exact h₂.ne (congrArg v hb)

theorem Gaps.force (h : Gaps S R u p q r) : Anchor S R u := by
  classical
  let P := fun n : ℕ => ∃ i j k : ℤ, Gaps S R u i j k ∧ i+k = n
  have hp := h.pos
  have ex : ∃ n, P n := ⟨(p+r).toNat,p,q,r,h,by omega⟩
  obtain ⟨i,j,k,g,he⟩ := Nat.find_spec ex
  have h₁ := g.pos
  have same : i = k := by
    by_contra hn
    have hk : ∀ {m : ℕ}, m < Nat.find ex → ¬ P m := Nat.find_min ex
    have low : ∀ a b c : ℤ, Gaps S R u a b c → a < c → a+c = Nat.find ex → False := by
      intro u v w f hl hw
      have hf := f.pos
      exact hk (m := w.toNat) (by omega) ⟨w-u,u+v,u,f.lower hl,by omega⟩
    exact (lt_or_gt_of_ne hn).elim (fun e => low i j k g e he)
      (fun e => low k j i g.left.right.left e (by omega))
  subst k
  exact g.emerge

theorem four_anchor (h : Four S R a b c d) (hab : v a < v b)
    (hbc : v b < v c) (hcd : v c < v d) : Anchor S R (a,b,c,d) := by
  have g : Gaps S R (a,b,c,d) (v b-v a) (v c-v b) (v d-v c) :=
    ⟨a,b,c,d,⟨h,hab,hbc,hcd⟩,Route.init,rfl,rfl,rfl⟩
  exact g.force

#print axioms Four.reflect
#print axioms Route.valid
#print axioms Four.ends
#print axioms Gaps.left
#print axioms Gaps.right
#print axioms Gaps.lower
#print axioms Gaps.emerge
#print axioms Gaps.force
#print axioms four_anchor
end
end DotsLift