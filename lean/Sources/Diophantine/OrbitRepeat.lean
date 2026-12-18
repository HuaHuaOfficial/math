import DotsOrbitJoint

namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

section 
variable {R : Type*} [Field R]

def step (h a : R) (X Y Z : Tri R) : Tri R :=
  let P := turn h X (turn h Y Z)
  scale (a / sum P) P

theorem scale_turn (h : R) (X Y : Tri R) (s : R) :
    turn h (scale s X) Y = scale (s^2) (turn h X Y) := by
  rw [exchange h Y,turn_scale,exchange h X Y,scale_scale,scale_scale]
  ring_nf

theorem step_scale_left (h a : R) (X Y Z : Tri R) {s t : R} (hs : s ≠ 0) (ht : t ≠ 0) :
    step h a (scale s X) (scale t Y) Z = step h a X Y Z := by
  let W := turn h X (turn h Y Z)
  let u := s^2 * (t^2)^2
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 (pow_ne_zero 2 ht))
  have h1 : turn h (scale s X) (turn h (scale t Y) Z) = scale u W := by
    rw [scale_turn,scale_turn,turn_scale,scale_scale]
  have h2 : sum (scale u W) = u * sum W := by simp only [sum,scale];ring
  unfold step
  dsimp only
  have ee : a / (u * sum W) * u = a / sum W := by
    by_cases he : sum W = 0
    · simp [he]
    · field_simp
  rw [h1,h2,scale_scale,ee]

theorem step_at {h a : R} {T P : Tri R}
    (ht : form h T = 0) (hp : pol h T P ≠ 0) (ha : sum P = a) (hn : a ≠ 0) :
    sum (turn h T (turn h T P)) ≠ 0 ∧ step h a T T P = P := by
  let u := -(pol h T P)^3
  have hu : u ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hp)
  have h1 : turn h T (turn h T P) = scale u P := back h T P ht
  have h2 : sum (scale u P) = u * a := by rw [←ha]; simp only [sum,scale];ring
  have he : a / (u*a) * u = 1 := by field_simp
  unfold step
  dsimp only
  rw [h1,h2,scale_scale,he]
  exact ⟨mul_ne_zero hu hn, by simp [scale]⟩
end

theorem lift_step (h a : ℚ) (x y z : Tri ℚ) :
    liftQ (step h a x y z) = move h a (liftQ x) (liftQ y) (liftQ z) := by
  have ht (X Y : Tri ℚ) : liftQ (turn h X Y) = turn (h:ℝ) (liftQ X) (liftQ Y) := by
    simp [turn,mix,pol,dot,grad,coeff,liftQ]
  have hs (X : Tri ℚ) : liftQ (scale (a / sum X) X) = normalized a (liftQ X) := by
    simp [liftQ,normalized,scale,sum]
  rw [step,hs,ht,ht]
  rfl

theorem proj_step (h a : ℚ) (x y z : Tri ℚ) :
    projK (step h a x y z) = step (h:K) (a:K) (projK x) (projK y) (projK z) := by
  have ht (X Y : Tri ℚ) : projK (turn h X Y) = turn (h:K) (projK X) (projK Y) := by
    simp [turn,mix,pol,dot,grad,coeff,projK]
  have hs (X : Tri ℚ) : projK (scale (a / sum X) X) =
      scale ((a:K) / sum (projK X)) (projK X) := by
    simp [projK,scale,sum]
  unfold step
  dsimp only
  rw [hs,ht,ht]

theorem step_witness {X Y : Tri ℝ} {U V : Tri K} (hX : PairPoint X U)
    (hY : PairPoint Y V) (z : Tri ℚ) (h a : ℚ) :
    ∃ x : Tri ℚ, liftQ x = move h a X Y (liftQ z) ∧ projK x = step (h:K) (a:K) U V (projK z) := by
  obtain ⟨x,s,hs,rfl,rfl⟩ := hX
  obtain ⟨y,t,ht,rfl,rfl⟩ := hY
  refine ⟨step h a x y z,?_,proj_step _ _ _ _ _⟩
  rw [lift_step]
  exact (step_scale_left (h:ℝ) a _ _ _ hs ht).symm

theorem ck_pol {α : Type*} {h : K} [TopologicalSpace α] {F G : α → Tri K} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) :
    ContinuousAt (fun t => pol h (F t) (G t)) x := by
  unfold pol dot grad coeff
  fun_prop

theorem ck_turn {α : Type*} {h : K} [TopologicalSpace α] {F G : α → Tri K} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) :
    ContinuousAt (fun t => turn h (F t) (G t)) x := by
  have c₁ := ck_pol (h:=h) hF hG
  have c₂ := ck_pol (h:=h) hG hF
  unfold turn mix
  fun_prop

theorem cont_step {h a : K} {T P : Tri K}
    (ht : form h T = 0) (hp : pol h T P ≠ 0) (ha : sum P = a) (hn : a ≠ 0) :
    Tendsto (fun x : Tri K × Tri K × Tri K => step h a x.1 x.2.1 x.2.2)
      (𝓝 (T,T,P)) (𝓝 P) := by
  let A := Tri K × Tri K × Tri K
  let f : A → Tri K := fun x => turn h x.1 (turn h x.2.1 x.2.2)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (by
    intro t
    exact ck_turn (h:=h) continuousAt_fst (ck_turn (h:=h) continuousAt_snd.fst continuousAt_snd.snd))
  have hs : Continuous (fun x => sum (f x)) := by unfold sum; fun_prop
  have hx : sum (f (T,T,P)) ≠ 0 := (step_at ht hp ha hn).1
  have hc : ContinuousAt (fun x : A => scale (a / sum (f x)) (f x)) (T,T,P) := by
    have hk : ContinuousAt (fun x : A => a / sum (f x)) (T,T,P) :=
      continuousAt_const.div hs.continuousAt hx
    unfold scale
    fun_prop
  have hm : Tendsto (fun x : A => step h a x.1 x.2.1 x.2.2) (𝓝 (T,T,P)) (𝓝 (step h a T T P)) := hc
  rwa [(step_at ht hp ha hn).2] at hm

#print axioms step_scale_left
#print axioms step_at
#print axioms step_witness
#print axioms cont_step
end
end DotsLift.Chord.Live
