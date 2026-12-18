import DotsOrbitTwin
/-! Real and rational levels and the three-coordinate replacement operation. -/
namespace DotsLift.Cloud
open DotsLift.Chord DotsLift.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {I : Type*} [Fintype I] {i j k : I} {R : Type*}

def pick (i j k : I) (x : I → R) : Tri R := (x i,x j,x k)

def patch [DecidableEq I] (i j k : I) (x : I → R) (u : Tri R) (r : I) :=
  if r=i then u.1 else if r=j then u.2.1 else if r=k then u.2.2 else x r

structure Three (i j k : I) : Prop where
  ij : i ≠ j
  ki : k ≠ i
  kj : k ≠ j

def level [Field R] [LinearOrder R] (a b : R) (x : I → R) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i) = a ∧ (∑ i, (x i)⁻¹) = b

def tags (i j : I) (x : I → ℚ) : Prop :=
  x i ≠ x j ∧ v (x i) = v (x j) ∧ ∀ k, k ≠ i → k ≠ j → v (x i) < v (x k)

def lift (x : I → ℚ) : I → ℝ := fun i => (x i:ℝ)

def base (a b : ℚ) (i j : I) : Set (I → ℝ) :=
  {X | ∃ x, lift x = X ∧ level a b x ∧ tags i j x}

def cloud (a b : ℚ) (i j : I) := closure (base a b i j)

theorem level.cast {a b : ℚ} {x : I → ℚ} (h : level a b x) :
    level (a:ℝ) (b:ℝ) (lift x) := by
  refine ⟨fun k => ?_,?_,?_⟩
  · change 0 < (x k : ℝ); exact_mod_cast (h.1 k)
  · simpa [lift] using congrArg (fun q : ℚ => (q:ℝ)) h.2.1
  · simpa [lift] using congrArg (fun q : ℚ => (q:ℝ)) h.2.2

theorem cont_pick : Continuous (pick (R:=ℝ) i j k) := by
  unfold pick; fun_prop

section
variable [DecidableEq I]

theorem cont_patch : Continuous (fun p : (I → ℝ) × Tri ℝ => patch i j k p.1 p.2) := by
  apply continuous_pi
  intro r
  unfold patch
  split_ifs <;> fun_prop

theorem patch_self (x : I → R) : patch i j k x (pick i j k x) = x := by
  ext r
  unfold patch pick
  split_ifs <;> simp_all

theorem lift_patch (x : I → ℚ) (u : Tri ℚ) :
    lift (patch i j k x u) = patch i j k (lift x) (liftQ u) := by
  funext r
  unfold lift patch liftQ
  split_ifs <;> rfl

theorem Three.patch_pick (h : Three i j k) (x : I → R) (u : Tri R) :
    pick i j k (patch i j k x u) = u := by
  simp [pick,patch,h.ij.symm,h.ki,h.kj]

theorem Three.diff [AddCommGroup R] (h : Three i j k)
    (x y : I → R) (he : ∀ r, r ≠ i → r ≠ j → r ≠ k → y r = x r) :
    (∑ r, y r) - ∑ r, x r = (y i-x i)+(y j-x j)+(y k-x k) := by
  rw [← Finset.sum_sub_distrib]
  have h₁ : ({i,j,k}:Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset h₁ (f:=fun r => y r - x r) (by
    intro r _ hr
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
    exact sub_eq_zero.mpr (he r hr.1 hr.2.1 hr.2.2))]
  rw [Finset.sum_insert (by simp [h.ij,h.ki.symm]),Finset.sum_insert (by simp [h.kj.symm]),
    Finset.sum_singleton,add_assoc]

theorem Three.bill {X : Type*} [AddCommGroup R] (h : Three i j k)
    (x : I → X) (u : Tri X) (w : I → X → R) :
    (∑ r, w r (patch i j k x u r)) - ∑ r, w r (x r) =
      (w i u.1 - w i (x i)) + (w j u.2.1 - w j (x j)) + (w k u.2.2 - w k (x k)) := by
  have h₁ := h.diff (fun r => w r (x r)) (fun r => w r (patch i j k x u r))
    (fun r hr hq ht => by simp only [patch,hr,hq,ht,if_false])
  simpa only [patch,h.ij.symm,h.ki,h.kj,if_false,if_true] using h₁

theorem Three.level_patch [Field R] [LinearOrder R] {a b : R} {x : I → R} {u : Tri R}
    (h : Three i j k) (hx : level a b x)
    (hp : 0<u.1 ∧ 0<u.2.1 ∧ 0<u.2.2)
    (hs : u.1+u.2.1+u.2.2 = x i+x j+x k)
    (ht : u.1⁻¹+u.2.1⁻¹+u.2.2⁻¹ = (x i)⁻¹+(x j)⁻¹+(x k)⁻¹) :
    level a b (patch i j k x u) := by
  refine ⟨fun r => ?_,?_,?_⟩
  · unfold patch
    split_ifs
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
    · exact hx.1 r
  · rw [←hx.2.1,←sub_eq_zero]
    exact (h.bill x u (fun _ v => v)).trans (by linear_combination hs)
  · rw [←hx.2.2,←sub_eq_zero]
    exact (h.bill x u (fun _ v => v⁻¹)).trans (by linear_combination ht)

theorem Three.tag_patch {x : I → ℚ} {u : Tri ℚ}
    (h : Three i j k) (hx : tags i j x)
    (he : u.1 ≠ u.2.1)
    (hv : v u.1 = v (x i)) (hw : v u.2.1 = v (x i)) (ht : v u.2.2 = v (x k)) :
    tags i j (patch i j k x u) := by
  have hij : patch i j k x u i = u.1 := by simp [patch]
  have hji : patch i j k x u j = u.2.1 := by simp [patch,h.ij.symm]
  refine ⟨by rwa [hij,hji],by rw [hij,hji,hv,hw],?_⟩
  intro r ri rj
  rw [hij,hv]
  unfold patch
  simp only [ri,rj,if_false]
  by_cases rk : r=k
  · rw [if_pos rk,ht]; exact hx.2.2 k h.ki h.kj
  rw [if_neg rk]; exact hx.2.2 r ri rj

#print axioms level.cast
#print axioms cont_patch
#print axioms Three.patch_pick
#print axioms Three.bill
#print axioms Three.level_patch
#print axioms Three.tag_patch
end
end
end DotsLift.Cloud