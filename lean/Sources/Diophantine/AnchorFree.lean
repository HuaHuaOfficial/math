import DotsAnchorPolar

/-! A local product of chord involutions has no fixed point. -/
namespace DotsLift.Chord
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

variable {R : Type*} [CommRing R]

def Aligned (X Y : Tri R) : Prop := ∃ u v : R, u ≠ 0 ∧ v ≠ 0 ∧ scale u X = scale v Y

variable (h : R) (P X Y : Tri R) (s t : R)

theorem scale_pol : pol h (scale s X) Y = s^2 * pol h X Y := by
  simp only [pol,dot,grad,coeff,scale];ring

theorem pol_scale : pol h X (scale s Y) = s * pol h X Y := by
  simp only [pol,dot,scale];ring

theorem scale_form : form h (scale s X) = s^3 * form h X := by
  simp only [form,sum,dual,scale];ring

theorem mix_pol : pol h (mix s t P X) P =
    3*s^2 * form h P + 2*s*t * pol h P X + t^2 * pol h X P :=
  polar h P X s t

theorem scale_scale : scale s (scale t X) = scale (s*t) X := by
  simp only [scale,mul_assoc]

theorem turn_scale : turn h X (scale s Y) = scale (s^2) (turn h X Y) := by
  rw [turn,pol_scale,scale_pol]
  apply Prod.ext
  · simp only [mix,scale,turn];ring
  · apply Prod.ext <;> simp only [mix,scale,turn] <;> ring

theorem exchange : turn h Y X = scale (-1) (turn h X Y) := by
  apply Prod.ext
  · simp only [mix,scale,turn];ring
  · apply Prod.ext <;> simp only [mix,scale,turn] <;> ring

theorem other_back (hp : form h P = 0) :
    turn h P (turn h X P) = scale (-(pol h P X)^3) X := by
  rw [exchange h P X,turn_scale,back h P X hp,scale_scale];ring_nf

theorem cross_pol (hp : form h P = 0) :
    pol h P (turn h X P) = (pol h P X)^2 := by
  rw [exchange h P X,pol_scale,left_pol h P X hp];ring

def area (P X Y : Tri R) :=
  P.1*(X.2.1*Y.2.2-X.2.2*Y.2.1) + P.2.1*(X.2.2*Y.1-X.1*Y.2.2) +
    P.2.2*(X.1*Y.2.1-X.2.1*Y.1)

section
variable [IsDomain R]

theorem level_area (G : Tri R) (hg : G ≠ 0)
    (hp : dot G P = 0) (hx : dot G X = 0) (hy : dot G Y = 0) : area P X Y = 0 := by
  by_contra h₀
  have a : area P X Y * G.1 = 0 := by
    unfold area; unfold dot at hp hx hy
    linear_combination (X.2.1*Y.2.2-X.2.2*Y.2.1)*hp + (Y.2.1*P.2.2-Y.2.2*P.2.1)*hx +
      (P.2.1*X.2.2-P.2.2*X.2.1)*hy
  have b : area P X Y * G.2.1 = 0 := by
    unfold area; unfold dot at hp hx hy
    linear_combination (X.2.2*Y.1-X.1*Y.2.2)*hp + (Y.2.2*P.1-Y.1*P.2.2)*hx +
      (P.2.2*X.1-P.1*X.2.2)*hy
  have c : area P X Y * G.2.2 = 0 := by
    unfold area; unfold dot at hp hx hy
    linear_combination (X.1*Y.2.1-X.2.1*Y.1)*hp + (Y.1*P.2.1-Y.2.1*P.1)*hx +
      (P.1*X.2.1-P.2.1*X.1)*hy
  exact hg (Prod.ext ((mul_eq_zero.mp a).resolve_left h₀)
    (Prod.ext ((mul_eq_zero.mp b).resolve_left h₀) ((mul_eq_zero.mp c).resolve_left h₀)))

theorem solve_span (h₁ : P.1 ≠ 0) (hp : form h P = 0) (hr : pol h X P ≠ 0)
    (ha : area P X Y = 0) : ∃ d a b : R, d ≠ 0 ∧ scale d Y = mix a b P X := by
  have sep : P.1*X.2.1-P.2.1*X.1 ≠ 0 ∨ P.1*X.2.2-P.2.2*X.1 ≠ 0 := by
    by_contra! hh
    have he : scale P.1 X = scale X.1 P :=
      Prod.ext (mul_comm _ _) (Prod.ext
        ((sub_eq_zero.mp hh.1).trans (mul_comm _ _))
        ((sub_eq_zero.mp hh.2).trans (mul_comm _ _)))
    have hh' := congrArg (fun D => pol h D P) he
    change pol h (scale P.1 X) P = pol h (scale X.1 P) P at hh'
    rw [scale_pol,scale_pol,taut,hp,mul_zero,mul_zero] at hh'
    exact mul_ne_zero (pow_ne_zero 2 h₁) hr hh'
  unfold area at ha
  rcases sep with hs|hs
  · refine ⟨_, Y.1*X.2.1-Y.2.1*X.1, P.1*Y.2.1-P.2.1*Y.1, hs, ?_⟩
    apply Prod.ext
    · simp only [scale,mix];ring
    · apply Prod.ext
      · simp only [scale,mix];ring
      · simp only [scale,mix];linear_combination ha
  · refine ⟨_, Y.1*X.2.2-Y.2.2*X.1, P.1*Y.2.2-P.2.2*Y.1, hs, ?_⟩
    apply Prod.ext
    · simp only [scale,mix];ring
    · apply Prod.ext
      · simp only [scale,mix];linear_combination -ha
      · simp only [scale,mix];ring

theorem tangent_unique (h₁ : P.1 ≠ 0) (hg : grad h P ≠ 0)
    (hp : form h P = 0) (hx : form h X = 0) (hy : form h Y = 0)
    (hr : pol h X P ≠ 0) (hs : pol h Y P ≠ 0)
    (ht : pol h P X = 0) (hu : pol h P Y = 0) : Aligned X Y := by
  have ha := level_area P X Y (grad h P) hg (show pol h P P = 0 by rw [taut,hp,mul_zero]) ht hu
  obtain ⟨d,a,b,hd,eq⟩ := solve_span h P X Y h₁ hp hr ha
  have e : pol h (scale d Y) P = pol h (mix a b P X) P := by rw [eq]
  rw [scale_pol,polar,hp,ht,mul_zero,mul_zero,zero_add,zero_add] at e
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] at e
    exact mul_ne_zero (pow_ne_zero 2 hd) hs e
  have f : form h (scale d Y) = form h (mix a b P X) := by rw [eq]
  rw [scale_form,expansion,hx,hy,hp,ht,mul_zero,mul_zero,mul_zero,mul_zero,zero_add,zero_add,
    add_zero] at f
  have haz := (mul_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_right hr)).resolve_right
    (pow_ne_zero 2 hb)
  refine ⟨b,d,hb,hd,?_⟩
  rw [eq,haz]
  simp only [scale,mix,zero_mul,zero_add]

theorem aligned_turn (he : Aligned X Y) :
    Aligned (turn h P X) (turn h P Y) := by
  obtain ⟨a,b,ha,hb,hh⟩ := he
  refine ⟨a^2,b^2,pow_ne_zero _ ha,pow_ne_zero _ hb,?_⟩
  rw [← turn_scale,← turn_scale,hh]

theorem recover (h₁ : P.1 ≠ 0) (hg : grad h P ≠ 0)
    (hp : form h P = 0) (hx : form h X = 0) (hy : form h Y = 0)
    (hr : pol h X P ≠ 0) (hs : pol h Y P ≠ 0)
    (hh : Aligned (turn h X P) (turn h Y P)) : Aligned X Y := by
  obtain ⟨a,b,ha,hb,eq⟩ := hh
  have e : pol h P (scale a (turn h X P)) = pol h P (scale b (turn h Y P)) := by rw [eq]
  rw [pol_scale,pol_scale,cross_pol h P X hp,cross_pol h P Y hp] at e
  by_cases he : pol h P X = 0
  · rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at e
    exact tangent_unique h P X Y h₁ hg hp hx hy hr hs he
      ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp ((mul_eq_zero.mp e.symm).resolve_left hb))
  have hf : pol h P Y ≠ 0 := by
    intro hf
    rw [hf,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at e
    exact mul_ne_zero ha (pow_ne_zero 2 he) e
  have f : turn h P (scale a (turn h X P)) = turn h P (scale b (turn h Y P)) := by rw [eq]
  rw [turn_scale,turn_scale,other_back h P X hp,other_back h P Y hp,scale_scale,scale_scale] at f
  exact ⟨_,_,mul_ne_zero (pow_ne_zero 2 ha) (neg_ne_zero.mpr (pow_ne_zero 3 he)),
    mul_ne_zero (pow_ne_zero 2 hb) (neg_ne_zero.mpr (pow_ne_zero 3 hf)),f⟩

theorem no_fixed (h₁ : P.1 ≠ 0) (hg : grad h P ≠ 0)
    (hp : form h P = 0) (hx : form h X = 0) (hy : form h Y = 0)
    (hr : pol h X P ≠ 0) (hs : pol h Y P ≠ 0) (hxy : ¬ Aligned X Y)
    (ht : t ≠ 0) : turn h X (turn h Y P) ≠ scale t P := by
  intro eq
  have eh : pol h X (turn h X (turn h Y P)) = pol h X (scale t P) := by rw [eq]
  rw [left_pol h X _ hx,pol_scale] at eh
  have hz : pol h X (turn h Y P) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero] at eh
    exact mul_ne_zero ht hr eh.symm
  have f : turn h X (turn h X (turn h Y P)) = turn h X (scale t P) := by rw [eq]
  rw [back h X _ hx,turn_scale] at f
  exact hxy (recover h P X Y h₁ hg hp hx hy hr hs
    ⟨_,_,pow_ne_zero 2 ht,neg_ne_zero.mpr (pow_ne_zero 3 hz),f.symm⟩)
end
#print axioms scale_pol
#print axioms turn_scale
#print axioms other_back
#print axioms level_area
#print axioms solve_span
#print axioms tangent_unique
#print axioms recover
#print axioms no_fixed
end
end DotsLift.Chord