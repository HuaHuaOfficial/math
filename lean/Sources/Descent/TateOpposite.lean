import ReceiverTateResidue
import ReceiverTateActual


/-! Uniform approximation of the true primitive logarithms by
one element on the inverse Hecke ray. In particular this proof
also covers the level-1 to level-2 transition. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
local notation "K₂" => ℂ_[2]

theorem first_eq {x y t : ℂ} (hn : y≠0) (h : Hop x y) (hp : y*t = -4096*x) :
    x^2/y = 1+(48+4096*y⁻¹)*(t/4096) := by
  have he : t/4096= -x/y := by field_simp;linear_combination hp
  rw [he]
  field_simp
  unfold Hop at h
  linear_combination -h

theorem next_eq {a b : K₂} (hn : b≠0) (h : b^2=a*((a+48)*b+4096)) :
    (4096*a/b^2)*(1+(48+4096*(a/4096))*(b/4096))=1 := by
  field_simp
  linear_combination -h

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem first_expansion (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰)
    (hi : Clean I.val 2) {u : ℤ_[2]} (hu : IsUnit u) :
    S.eis o (I.val*dyadic S.ω) =
      1+(48+4096*(jump o (dyadic (1-S.ω)) I.val)⁻¹)*(seq S o I.val u 0/4096) := by
  have hn : jump o (dyadic (1-S.ω)) I.val ≠ 0 :=
    div_ne_zero (Delta_ne o I) (Delta_ne o (I*Dyadic.prime (1-S.ω)))
  rw [← first_eq hn (hop_at_center S o hd hm I hi) (cross_product S o hd hm I hi hu),
    old S o hm,back,jump,div_div_eq_mul_div]
  ring

include hσ

theorem log_residue (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    C8 (eisLog σ (table S o I.val (n+1) u)) (σ (seq S o I.val u n)/4096) := by
  rw [oddValue_at S o _ hu]
  cases n with
  | zero =>
    change C8 (eisLog σ (first S o I.val)) _
    rw [eq_neg_of_add_eq_zero_left (eisLog_cancel σ _ _ (first_norm S o hd hm I hi)),
      eisLog,neg_neg,first_expansion S o hd hm I hi hu]
    simp only [map_add,map_mul,map_one,map_ofNat,map_div₀,map_inv₀]
    have hv := h_unit S o hσ hd hm I
    have hi' : ‖(σ (jump o (dyadic (1-S.ω)) I.val))⁻¹‖ = 1 := by rw [norm_inv,hv,inv_one]
    exact (step_residue hi'
      (vertical_unit S o hσ hd hm I hi hu 0) rfl).2
  | succ n =>
    change C8 (-log48 (σ (E o S.e I.val n u))) _
    have h₁ := vertical_unit S o hσ hd hm I hi hu n
    have h₂ := vertical_unit S o hσ hd hm I hi hu (n+1)
    have hn : σ (seq S o I.val u (n+1)) ≠ 0 := by
      intro hz;rw [hz,zero_div,norm_zero] at h₂;norm_num at h₂
    rw [E_as_ratio S o hd I hi hu,map_div₀,map_mul,map_pow,map_ofNat]
    have hs := next_eq (a := σ (seq S o I.val u n)) hn ((vertical_step o S.e hd I hi hu n).map σ)
    rw [← eq_neg_of_add_eq_zero_right (cancel_log _ _ hs)]
    exact (step_residue h₁ h₂ rfl).2

theorem log_square (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    C8 (eisLog σ (table S o I.val (n+2) u)^2) (eisLog σ (table S o I.val (n+1) u)) := by
  have hb := vertical_unit S o hσ hd hm I hi hu (n+1)
  have hc := step_square (vertical_unit S o hσ hd hm I hi hu n) hb
    (normalized_step S o hd I hi hu n)
  refine ((log_residue S o hσ hd hm I hi hu (n+1)).pow2 ?_ hb.le).trans
    (hc.trans (log_residue S o hσ hd hm I hi hu n).symm)
  rw [eisLog,norm_neg]
  exact Near.integral (table_close S o hσ hd hm I hi _ _)

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.log_residue
#print axioms DotsCurve.Center.Receiver.CM.Tate.log_square
end


/-! At the split prime, the difference of opposite CM logarithms has
a strictly better square congruence than either individual logarithm.
This allows summing over *arbitrarily and independently* labelled ideal
classes without a factor depending on the class number. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open IsUltrametricDist
local notation "K₂" => ℂ_[2]

theorem sum_norm_le {ι : Type} (t : Finset ι) (u : ι → K₂) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ i ∈ t, u i‖ ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans (max_le (hu a) ih)

theorem sum_square {ι : Type} (t : Finset ι) (u v : ι → K₂) (hu : ∀ i, ‖u i‖≤1)
    (hv : ∀ i, C8 (u i^2) (v i)) :
    ‖(∑ i ∈ t, u i)^2-∑ i ∈ t, v i‖ ≤ 1/2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    set y := ∑ i ∈ t, u i
    set z := ∑ i ∈ t, v i
    rw [show (u a+y)^2-(v a+z)=u a^2-v a+(y^2-z)+2*(u a*y) by ring]
    refine (norm_add_le_max _ _).trans (max_le
      ((norm_add_le_max _ _).trans (max_le (le_trans (hv a) (by norm_num)) ih)) ?_)
    rw [norm_mul,two_norm,norm_mul]
    exact mul_le_of_le_one_right (by norm_num)
      (mul_le_one₀ (hu a) (norm_nonneg _) (sum_norm_le t u hu))

def Gap (x y : K₂) : Prop := ‖x‖<1 ∧ ‖x^2-y‖<1/2

theorem gap_step {x y u v : K₂} (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hu : C8 (x^2) u) (hv : C8 (y^2) v) (h : ‖u-v‖<1) :
    Gap (x-y) (u-v) := by
  have h₀ : ‖x-y‖≤1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have hr : ‖(x^2-u)-(y^2-v)‖≤1/8 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hu (by rw [norm_neg];exact hv))
  have he : (x-y)^2 = (x^2-u)-(y^2-v)+(u-v)+(-2*y)*(x-y) := by ring
  have hs : ‖x-y‖<1 := by
    have hp : ‖(x-y)^2‖<1 := by
      rw [he]
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt
        (lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hr (by norm_num)) h)) ?_)
      rw [norm_mul,norm_mul,norm_neg,two_norm]
      exact lt_of_le_of_lt ((mul_le_of_le_one_right (by positivity) h₀).trans
        (mul_le_of_le_one_right (by norm_num) hy)) (by norm_num)
    rw [norm_pow] at hp
    by_contra! h'
    exact not_lt_of_ge (one_le_pow₀ h') hp
  refine ⟨hs,?_⟩
  rw [he,show (x^2-u)-(y^2-v)+(u-v)+ -2*y*(x-y)-(u-v)=
    (x^2-u)-(y^2-v)+ -2*y*(x-y) by ring]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hr (by norm_num)) ?_)
  rw [norm_mul,norm_mul,norm_neg,two_norm,mul_assoc]
  exact mul_lt_of_lt_one_right (by norm_num) (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hy) hs)

theorem Gap.add {x y u v : K₂} (h : Gap x y) (k : Gap u v) :
    Gap (x+u) (y+v) := by
  refine ⟨lt_of_le_of_lt (norm_add_le_max _ _) (max_lt h.1 k.1),?_⟩
  rw [show (x+u)^2-(y+v)=x^2-y+(u^2-v)+2*(x*u) by ring]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt
    (lt_of_le_of_lt (norm_add_le_max _ _) (max_lt h.2 k.2)) ?_)
  rw [norm_mul,two_norm,norm_mul]
  exact mul_lt_of_lt_one_right (by norm_num)
    (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.1.le) k.1)

theorem sum_gap {ι : Type} (t : Finset ι) (u v : ι → K₂) (h : ∀ i, Gap (u i) (v i)) :
    Gap (∑ i ∈ t, u i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Gap]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.sum_square
#print axioms DotsCurve.Center.Receiver.CM.Tate.gap_step
#print axioms DotsCurve.Center.Receiver.CM.Tate.sum_gap
end


/-! A class trace retains a fractional valuation even after the involution
u ↦ −u is identified by the logarithmic coordinate. The choices of lifts
in the different classes can be completely independent. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder IsUltrametricDist
local notation "K₂" => ℂ_[2]

theorem norm_stays {x y : K₂} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  exact calc
    ‖x‖ = ‖x-y+y‖ := by rw [sub_add_cancel]
    _ = ‖y‖ := by rw [norm_add_eq_max_of_norm_ne_norm h.ne,max_eq_right h.le]

private theorem norm_tau {f : ℕ → K₂} (h₀ : ‖f 0‖=1/2)
    (h : ∀ n, Gap (f (n+1)) (f n)) (n : ℕ) :
    1/2≤‖f n‖ ∧ ‖f n‖^(2^n:ℕ)=1/2 := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have hs : ‖f (n+1)‖^2=‖f n‖ := by
      rw [←norm_pow]
      exact norm_stays (lt_of_lt_of_le (h n).2 ih.1)
    refine ⟨?_,?_⟩
    · have hv := (h n).1
      nlinarith [ih.1,norm_nonneg (f (n+1))]
    · rw [pow_succ',pow_mul,hs]; exact ih.2

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
    (B : Reps A N q)

def ray (σ : ℂ →+* K₂) (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :=
  eisLog σ (table S o (B.rep c).val (n+2) u)

def deltaRay (σ : ℂ →+* K₂) (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :=
  ray S o B σ n c u - ray S o B σ n c (-u)

def foldRay (σ : ℂ →+* K₂) (n : ℕ) (x : ClassGroup A → ℤ_[2]ˣ) :=
  ∑ c, (ray S o B σ n c (x c) + ray S o B σ n c (-x c))

variable [Ring.HasFiniteQuotients A] [Fact p.Prime] (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hd hm

theorem delta_zero (σ : ℂ →+* K₂) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    deltaRay S o B σ 0 c u = 2*ray S o B σ 0 c u := by
  have h := eisLog_cancel σ _ _ (table_pair S o hd hm (B.rep c) ((B.hN c).smaller hd) 1 u)
  have he : red 2 ((u:ℤ_[2])+2^1)=red 2 (↑(-u):ℤ_[2]) := by
    change _ = red 2 (-(u:ℤ_[2]))
    rw [←sub_eq_zero,←map_sub,red_zero]
    obtain ⟨a,ha⟩ := unit_odd u.isUnit
    exact ⟨a+1,by linear_combination 2*ha⟩
  rw [by_residue S o _ _ he] at h
  change ray S o B σ 0 c u + ray S o B σ 0 c (-u) = 0 at h
  rw [deltaRay,eq_neg_of_add_eq_zero_right h,sub_neg_eq_add,two_mul]

include hσ

theorem ray_norm (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    ‖ray S o B σ n c u‖ ≤ 1 := by
  rw [ray,eisLog,norm_neg]
  exact Near.integral (table_close S o hσ hd hm _ ((B.hN c).smaller hd) _ u)

theorem delta_lt (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    ‖deltaRay S o B σ n c u‖ < 1 := by
  induction n with
  | zero =>
    rw [delta_zero S o B hd hm,norm_mul,two_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num)
      (ray_norm S o hσ B hd hm 0 c u)) (by norm_num)
  | succ n ih =>
    exact (gap_step (ray_norm S o hσ B hd hm (n+1) c u) (ray_norm S o hσ B hd hm _ c (-u))
      (log_square S o hσ hd hm _ ((B.hN c).smaller hd) u.isUnit (n+1))
      (log_square S o hσ hd hm _ ((B.hN c).smaller hd) (-u).isUnit (n+1)) ih).1

include hu

theorem initial_unit (x : ClassGroup A → ℤ_[2]ˣ) :
    ‖∑ c, ray S o B σ 0 c (x c)‖ = 1 := by
  have h := sum_square Finset.univ (fun c => ray S o B σ 0 c (x c))
    (fun c => eisLog σ (table S o (B.rep c).val 1 (x c)))
    (fun c => ray_norm S o hσ B hd hm 0 c _)
    (fun c => log_square S o hσ hd hm _ ((B.hN c).smaller hd) (x c).isUnit 0)
  have h₀ (c) : eisLog σ (table S o (B.rep c).val 1 (x c)) =
      -eisLog σ (S.eis o ((B.rep c).val*dyadic S.ω)) := by
    rw [oddValue_at S o _ (x c).isUnit]
    exact eq_neg_of_add_eq_zero_left
      (eisLog_cancel σ _ _ (first_norm S o hd hm _ ((B.hN c).smaller hd)))
  have hn : ‖∑ c, eisLog σ (table S o (B.rep c).val 1 (x c))‖ = 1 := by
    simp_rw [h₀]
    rw [Finset.sum_neg_distrib,logTrace S o hσ hd hm B hu,neg_neg,incl_norm,
      PadicInt.isUnit_iff.mp S.unit]
  have ht := (norm_stays (lt_of_le_of_lt h (by rw [hn];norm_num))).trans hn
  rw [norm_pow] at ht
  nlinarith [norm_nonneg (∑ c,ray S o B σ 0 c (x c))]

theorem opposite_norm (x : ClassGroup A → ℤ_[2]ˣ) (n : ℕ) :
    ‖foldRay S o B σ (n+1) x‖^(2^(n+1):ℕ)=1/2 := by
  let d := fun n => ∑ c, deltaRay S o B σ n c (x c)
  have h₀ : ‖d 0‖=1/2 := by
    dsimp only [d]
    simp_rw [delta_zero S o B hd hm σ]
    rw [←Finset.mul_sum,norm_mul,two_norm,initial_unit S o hσ B hd hm hu, mul_one]
  have h (m) : Gap (d (m+1)) (d m) := by
    refine sum_gap Finset.univ _ _ (fun c => ?_)
    exact gap_step (ray_norm S o hσ B hd hm (m+1) c (x c))
      (ray_norm S o hσ B hd hm _ c (-x c))
      (log_square S o hσ hd hm _ ((B.hN c).smaller hd) (x c).isUnit (m+1))
      (log_square S o hσ hd hm _ ((B.hN c).smaller hd) (-x c).isUnit (m+1))
      (delta_lt S o hσ B hd hm m c (x c))
  have he : ‖foldRay S o B σ (n+1) x-d (n+1)‖ ≤ 1/2 := by
    dsimp only [foldRay,d,deltaRay]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,show ∀ a b : K₂, a+b-(a-b)=2*b by (intros;ring),norm_mul,two_norm]
    exact mul_le_of_le_one_right (by norm_num) (sum_norm_le Finset.univ _
      (fun c => ray_norm S o hσ B hd hm (n+1) c (-x c)))
  have hg : 1/2<‖d (n+1)‖ := by
    have hx := norm_stays (lt_of_lt_of_le (h n).2 (norm_tau h₀ h n).1)
    rw [norm_pow] at hx
    nlinarith [(h n).1,(norm_tau h₀ h n).1,norm_nonneg (d (n+1))]
  rw [norm_stays (lt_of_le_of_lt he hg)]
  exact (norm_tau h₀ h _).2

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.initial_unit
#print axioms DotsCurve.Center.Receiver.CM.Tate.opposite_norm
end
