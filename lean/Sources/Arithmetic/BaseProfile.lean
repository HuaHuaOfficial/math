import AstraSlope

/-! The initial increment profile for a finite ensemble of integer
directions, with signs and repeated directions counted. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I X : Type*}

theorem cost_on {L : List X} {φ ψ : X → ℝ} (h : ∀ x ∈ L, φ x ≤ ψ x) :
    cost φ L ≤ cost ψ L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih =>
    exact add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem total_on (J : Law I) (A : I → List X) {φ ψ : X → ℝ}
    (h : ∀ i, ∀ x ∈ A i, φ x ≤ ψ x) : total J A φ ≤ total J A ψ :=
  J.mono fun i => cost_on (h i)

theorem total_congr (J : Law I) (A : I → List X) {φ ψ : X → ℝ}
    (h : ∀ i, ∀ x ∈ A i, φ x = ψ x) : total J A φ = total J A ψ :=
  le_antisymm (total_on J A (fun i x hx => (h i x hx).le))
    (total_on J A (fun i x hx => (h i x hx).ge))

def directions (P H : ℕ) (D : I → List ℤ) (i : I) := (D i).map (slopeLaw P H)

def admissible (H X : ℕ) (D : I → List ℤ) : Prop :=
  ∀ i, ∀ d ∈ D i, d ≠ 0 ∧ d.natAbs * (2*H) ≤ X

def freq (J : Law I) (D : I → List ℤ) (r : ℕ) :=
  total J D (fun d => if d.natAbs=r then 1 else 0)

theorem profile_base (J : Law I) (D : I → List ℤ) (P H : ℕ) (x : ZMod P) :
    profile J (directions P H D) 0 x =
      total J D (fun d => (slopeLaw P H d).delta.atom x) := by
  simp [profile,liftScore,total,directions,cost,Function.comp_def]

theorem base_zero (J : Law I) (D : I → List ℤ) {P H X s : ℕ}
    (hl : ∀ i, (D i).length = s) (hd : admissible H X D) (hP : 2*X < P) :
    profile J (directions P H D) 0 0 = (s:ℝ)/(2*H+1) := by
  rw [profile_base]
  have he (i : I) (d : ℤ) (h : d ∈ D i) :
      (slopeLaw P H d).delta.atom 0 = 1/(2*(H:ℝ)+1) :=
    slope_zero d (hd i d h).1 ((hd i d h).2.trans_lt (by omega))
  rw [total_congr J D (ψ := fun _ => 1/(2*(H:ℝ)+1)) he]
  simp [total,cost,hl,div_eq_mul_inv]

theorem base_support (J : Law I) (D : I → List ℤ) {P H X : ℕ}
    (hd : admissible H X D) (x : ZMod P)
    (hx : x ∉ (short X).image (fun n : ℤ => (n:ZMod P))) :
    profile J (directions P H D) 0 x = 0 := by
  rw [profile_base]
  have he (i : I) (d : ℤ) (h : d ∈ D i) : (slopeLaw P H d).delta.atom x = 0 := by
    by_contra ht
    obtain ⟨n,hn,he,_⟩ := slope_represent d (hd i d h).2 x ht
    exact hx (mem_image.mpr ⟨n,hn,he⟩)
  rw [total_congr J D (ψ := fun _ => 0) he]
  simp [total,cost]

theorem base_divisors (J : Law I) (D : I → List ℤ) {P H X : ℕ}
    (hd : admissible H X D) (hP : 2*X < P) (n : ℤ) (hn : n ∈ short X) (hn0 : n ≠ 0) :
    profile J (directions P H D) 0 (n : ZMod P) ≤
      (1/(2*(H:ℝ)+1)) * ∑ r ∈ n.natAbs.divisors, freq J D r := by
  let F := fun d : ℤ => fun r : ℕ => if d.natAbs = r then (1:ℝ) else 0
  let S := n.natAbs.divisors
  have he (i : I) (d : ℤ) (h : d ∈ D i) :
      (slopeLaw P H d).delta.atom (n:ZMod P) ≤
        (1/(2*(H:ℝ)+1)) * ∑ r ∈ S, F d r := by
    obtain ⟨hd0,hx⟩ := hd i d h
    by_cases h0 : (slopeLaw P H d).delta.atom (n:ZMod P) = 0
    · rw [h0]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold F; split <;> simp)
    have hm : d.natAbs ∈ S := Nat.mem_divisors.mpr
      ⟨slope_lift d hx hP hn h0,by omega⟩
    have hu := slope_one d hd0 (hx.trans_lt (by omega : X<P)) (n:ZMod P)
    simpa [F,hm] using hu
  rw [profile_base]
  refine (total_on J D he).trans (le_of_eq ?_)
  rw [total_scale]
  simp only [total,cost_sum,avg_sum,freq,F,S]

theorem off_pointwise (J : Law I) (D : I → List ℤ) {P H X : ℕ}
    (hd : admissible H X D) (hP : 2*X < P) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ r : ℕ, 0 < r → freq J D r ≤ C * tau r)
    (n : ℤ) (hn : n ∈ short X) :
    off (profile J (directions P H D) 0) (n:ZMod P) ≤
      (C/(2*H+1)) * tau n.natAbs ^ 2 := by
  by_cases h : (n:ZMod P) = 0
  · rw [off,ite_eq_left h]
    positivity
  have hn0 : n ≠ 0 := by intro hz; simp [hz] at h
  rw [off,ite_eq_right h]
  refine (base_divisors J D hd hP n hn hn0).trans ?_
  have ht : ∑ r ∈ n.natAbs.divisors, freq J D r ≤
      ∑ _ ∈ n.natAbs.divisors, C * tau n.natAbs := by
    refine sum_le_sum fun r hr => ?_
    obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hr
    exact (hf r (Nat.pos_of_dvd_of_pos h1 (by omega))).trans
      (mul_le_mul_of_nonneg_left (tau_dvd h1 h2) hC)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 1/(2*H+1))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  unfold tau
  exact le_of_eq (by ring)

end AstraMean.GP
#check AstraMean.GP.off_pointwise
#print axioms AstraMean.GP.base_zero
#print axioms AstraMean.GP.base_support
#print axioms AstraMean.GP.off_pointwise
