import DotsAnchorFree
import DotsAnchorOrbit
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt

namespace DotsLift.Chord
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

def liftQ (P : Tri ℚ) : Tri ℝ := ((P.1 : ℝ),(P.2.1 : ℝ),(P.2.2 : ℝ))
def Rational (P : Tri ℝ) : Prop := ∃ p : Tri ℚ, P = liftQ p

theorem rat_scale {P : Tri ℝ} (hr : Rational P) (s : ℚ) :
    Rational (scale (s:ℝ) P) := by
  obtain ⟨p,rfl⟩ := hr
  exact ⟨scale s p, by simp [scale,liftQ]⟩

theorem rat_turn {P X : Tri ℝ} (hr : Rational P) (hx : Rational X) (h : ℚ) :
    Rational (turn (h:ℝ) X P) := by
  obtain ⟨p,rfl⟩ := hr
  obtain ⟨x,rfl⟩ := hx
  refine ⟨turn h x p,?_⟩
  simp [turn,mix,pol,dot,grad,coeff,liftQ]

theorem rat_rot {P : Tri ℝ} (hr : Rational P) : Rational (rot P) := by
  obtain ⟨p,rfl⟩ := hr
  exact ⟨rot p,rfl⟩

def mass (X : Tri ℝ) := |X.1|+|X.2.1|+|X.2.2|
def point (x y z : ℚ) : Tri ℝ := liftQ (x,y,z)
def unitQ (x y z : ℚ) : Tri ℝ := scale (mass (point x y z))⁻¹ (point x y z)

theorem mass_pos {x : ℚ} (y z : ℚ) (hx : x ≠ 0) : 0 < mass (point x y z) := by
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  change 0 < |(x:ℝ)| + |(y:ℝ)| + |(z:ℝ)|
  positivity

theorem unitQ_mass {x : ℚ} (y z : ℚ) (hx : x ≠ 0) : mass (unitQ x y z) = 1 := by
  have hv := mass_pos y z hx
  have hm (t : ℝ) (X : Tri ℝ) : mass (scale t X) = |t| * mass X := by
    simp only [mass,scale,abs_mul];ring
  rw [unitQ,hm,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']

theorem unitQ_rat (x y z : ℚ) : Rational (unitQ x y z) := by
  have hi : (mass (point x y z))⁻¹ = (((|x|+|y|+|z|)⁻¹ : ℚ) : ℝ) := by
    simp [mass,point,liftQ]
  rw [unitQ,hi]
  exact rat_scale ⟨(x,y,z),rfl⟩ _

theorem unitQ_plane {x y z h : ℚ} (hp : DotsLift.Binary.Plane h x y z) :
    form (h:ℝ) (unitQ x y z) = 0 := by
  have hf : form (h:ℝ) (point x y z) = 0 := by
    apply sub_eq_zero.mpr
    simp only [point,liftQ,sum,dual]
    unfold DotsLift.Binary.Plane at hp
    exact_mod_cast hp
  rw [unitQ,scale_form,hf,mul_zero]

theorem aligned_ratio {p q : Tri ℝ} (he : Aligned p q) :
    p.2.2/p.1 = q.2.2/q.1 := by
  obtain ⟨s,t,hs,ht,hst⟩ := he
  have h₀ : (scale s p).2.2/(scale s p).1 = (scale t q).2.2/(scale t q).1 := by rw [hst]
  simpa only [scale,mul_div_mul_left _ _ hs,mul_div_mul_left _ _ ht] using h₀

theorem unitQ_distinct {x y z u v' w : ℚ} (hx : x ≠ 0) (hu : u ≠ 0)
    (h : v (z/x) < v (w/u)) : ¬Aligned (unitQ x y z) (unitQ u v' w) := by
  intro e
  have h₀ := aligned_ratio e
  rw [unitQ,unitQ] at h₀
  simp only [scale] at h₀
  rw [mul_div_mul_left _ _ (inv_ne_zero (mass_pos y z hx).ne'),
    mul_div_mul_left _ _ (inv_ne_zero (mass_pos v' w hu).ne')] at h₀
  simp only [point,liftQ] at h₀
  have hr : z / x = w / u := by exact_mod_cast h₀
  exact (ne_of_lt h) (congrArg v hr)

theorem mass_box {p : Tri ℝ} (hp : mass p = 1) :
    p ∈ Icc ((-1,-1,-1) : Tri ℝ) (1,1,1) := by
  unfold mass at hp
  have a := abs_nonneg p.1
  have b := abs_nonneg p.2.1
  have c := abs_nonneg p.2.2
  have x := abs_le.mp (show |p.1| ≤ 1 by linarith)
  have y := abs_le.mp (show |p.2.1| ≤ 1 by linarith)
  have z := abs_le.mp (show |p.2.2| ≤ 1 by linarith)
  exact ⟨⟨x.1,y.1,z.1⟩,x.2,y.2,z.2⟩

def Cluster (h : ℝ) (q : Tri ℝ) : Prop :=
  form h q = 0 ∧ q ≠ 0 ∧ ∀ s ∈ 𝓝 q, ∃ X Y : Tri ℝ, X ∈ s ∧ Y ∈ s ∧
    Rational X ∧ Rational Y ∧ form h X = 0 ∧ form h Y = 0 ∧ ¬Aligned X Y

theorem cluster_of_high {h : ℚ} (H : ∀ k : ℕ, DotsLift.Binary.High h k) :
    ∃ q : Tri ℝ, Cluster (h:ℝ) q := by
  classical
  unfold DotsLift.Binary.High at H
  choose x y z hz using H
  let U : ℕ → Tri ℝ := fun k => unitQ (x k) (y k) (z k)
  have hm : ∀ k, mass (U k) = 1 := fun k => unitQ_mass _ _ (hz k).2.1
  have hf : ∀ k, form (h:ℝ) (U k) = 0 := fun k => unitQ_plane (hz k).1
  obtain ⟨q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun k => mass_box (hm k))
  have hc : Continuous (form (h:ℝ)) := by unfold form sum dual;fun_prop
  have hc' : Continuous mass := by unfold mass;fun_prop
  have hv := (hc.tendsto q).comp ht
  have hm' := (hc'.tendsto q).comp ht
  have hh : form (h:ℝ) q = 0 := tendsto_nhds_unique hv (by
    simpa only [Function.comp_def,hf] using (tendsto_const_nhds (x:=(0:ℝ))
      (f:=(atTop : Filter ℕ))))
  have hh' : mass q = 1 := tendsto_nhds_unique hm' (by
    simpa only [Function.comp_def,hm] using (tendsto_const_nhds (x:=(1:ℝ))
      (f:=(atTop : Filter ℕ))))
  have hq : q ≠ 0 := by intro he; rw [he] at hh';norm_num [mass] at hh'
  refine ⟨q,hh,hq,?_⟩
  intro s hs
  have hne : ∀ᶠ k in atTop, U (φ k) ∈ s := ht.eventually hs
  obtain ⟨i,hi⟩ := hne.exists
  let D := v (z (φ i) / x (φ i))
  obtain ⟨j,hj,hj'⟩ := (hne.and (hφ.tendsto_atTop.eventually (eventually_gt_atTop D.natAbs))).exists
  have hlow := (hz (φ j)).2.2.2.2
  have hlt : D < v (z (φ j) / x (φ j)) := by omega
  exact ⟨U (φ i),U (φ j),hi,hj,unitQ_rat _ _ _,unitQ_rat _ _ _,hf _,hf _,
    unitQ_distinct (hz _).2.1 (hz _).2.1 hlt⟩

theorem cluster_of_anchor {x y z h : ℚ} (hp : DotsLift.Binary.Plane h x y z)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (he : x ≠ y) (hv : v x = v y)
    (hne : v x ≠ v z) : ∃ q : Tri ℝ, Cluster (h:ℝ) q :=
  cluster_of_high (DotsLift.Binary.high_of_anchor hp hx hy hz he hv hne)

#print axioms rat_turn
#print axioms unitQ_mass
#print axioms unitQ_rat
#print axioms unitQ_plane
#print axioms unitQ_distinct
#print axioms cluster_of_high
#print axioms cluster_of_anchor
end
end DotsLift.Chord