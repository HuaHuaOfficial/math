import DotsDyadicWide
import DotsExactReceiver

/-! One open cone in the sheared plane, with a numerical margin
independent of K. This is support for a simultaneous witness and
does not partition a parameter range. No asymptotic is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace DotsExact
open DotsCurve DotsRectangle DotsRaw DotsPlan DotsScaled G5.AstraCount
open Reciprocal

def Ribbon (K : ℕ) (x y : ℕ) : Prop :=
  87*y + 5*x < 5*K*y ∧ 5*K*y < 88*y+5*x

theorem cone_margin {K : ℕ} (hk : 32≤K) {x y : ℝ}
    (hl : 87*y+5*x < 5*(K:ℝ)*y) (hu : 5*(K:ℝ)*y < 88*y+5*x) :
    0<y ∧ 14*y<x ∧ x<(K:ℝ)*y ∧
    (x-y)*((K:ℝ)*y-x)/125 < RF K x y ∧
    RF K x y < (x-y)*((K:ℝ)*y-x)/10 := by
  have hy : 0<y := by linarith
  have hxy : 14*y<x := by
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (32:ℝ)≤K) hy.le]
  have h₀ : 0<x-y := by linarith
  have h₁ : 0<(K:ℝ)*y-x := by linarith
  refine ⟨hy,hxy,by linarith,?_,?_⟩
  · unfold RF
    linarith [mul_lt_mul_of_pos_right hl h₀,mul_lt_mul_of_pos_right hxy hy,sq_pos_of_pos hy]
  · unfold RF
    linarith [mul_lt_mul_of_pos_right hu h₀,mul_lt_mul_of_pos_right hxy hy,sq_pos_of_pos hy]

theorem ribbon_point {K x y : ℕ} (hk : 32≤K) (h : Ribbon K x y) :
    0 < (y:ℝ) ∧ Band K ((x:ℚ)/y) 0 (1/10) := by
  have hl : 87*(y:ℝ)+5*x < 5*(K:ℝ)*y := by exact_mod_cast h.1
  have hu : 5*(K:ℝ)*y < 88*y+5*x := by exact_mod_cast h.2
  obtain ⟨hy,h₁,-,-,h₂⟩ := cone_margin hk hl hu
  refine ⟨hy,?_⟩
  rintro a b ⟨ha,hb⟩
  push_cast at ha hb
  have ea := sub_eq_zero.mp (abs_nonpos_iff.mp ha)
  have eb := sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  rw [ea,eb]
  push_cast
  constructor
  · field_simp
    linarith
  · unfold RF at h₂ ⊢
    field_simp
    linarith

namespace Window
variable {N : ℕ} (w : Window N)

def RibbonPoint (z : ℕ × ℕ) : Prop :=
  z.1 ≡ w.A*w.a [MOD w.A*w.L^3] ∧ z.2 ≡ w.b [MOD w.A*w.L^3] ∧
  Ribbon (K₀ N) z.1 z.2 ∧ 0 < w.weight z

theorem ribbon_sample {z : ℕ × ℕ} (h : w.RibbonPoint z) :
    Sample (K₀ N) (1/10) (w.mu z) := by
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy,hc,hw⟩ := h
  obtain ⟨hH,hB⟩ := ribbon_point w.plan.low hc
  have hi : Inside ((x:ℚ)/y) 0 ((x:ℝ)/y) ((y:ℝ)/y) := by
    unfold Inside
    push_cast
    simp [div_self hH.ne']
  have s := project_witness w.admiss hB hH hi (weight_to_raw w.raw hx hy hw)
  obtain ⟨hd,-,hm⟩ := w.residue _ _ s.xclass s.yclass
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,w.plan,s,hd,hm,rfl⟩

end Window

def BroadJoint (P : ℚ → Prop) : Prop :=
  ∀ (N : ℕ) (hN : 3≤N), ∃ z : ℕ × ℕ,
    (chosen N hN).RibbonPoint z ∧ P ((chosen N hN).mu z)

theorem broad_compare (B : ℕ) :
    BroadJoint (RealTestAt B) ↔ BroadJoint RankHere := by
  constructor
  · intro hh N hN
    obtain ⟨z,hz,h⟩ := hh N hN
    exact ⟨z,hz,(real_test_iff ((chosen N hN).ribbon_sample hz) B).mp h⟩
  · intro hh N hN
    obtain ⟨z,hz,h⟩ := hh N hN
    exact ⟨z,hz,(real_test_iff ((chosen N hN).ribbon_sample hz) B).mpr h⟩

theorem broad_sample {N : ℕ} {m : ℚ} (s : Sample (K₀ N) (1/10) m) (h : RankHere m) :
    WidePoint (4*((N:ℚ)+5)) := by
  obtain ⟨t,x,y,ht,-,-,hm,hF,hx,hxy⟩ := s.get_point h
  rw [←k_cast N]
  exact ⟨t,m,x,y,ht,by linarith,s.gates.2.2.2.1,s.gates.2.2.2.2.1,hF,hx,hxy⟩

theorem full_of_broad (h : BroadJoint RankHere) : Full := by
  apply full_of_wide
  intro N hN
  obtain ⟨z,hz,hr⟩ := h N hN
  exact broad_sample ((chosen N hN).ribbon_sample hz) hr

theorem full_of_broad_test {B : ℕ} (h : BroadJoint (RealTestAt B)) : Full :=
  full_of_broad ((broad_compare B).mp h)

end DotsExact
#print DotsExact.BroadJoint
#check DotsExact.full_of_broad_test
#print axioms DotsExact.cone_margin
#print axioms DotsExact.Window.ribbon_sample
#print axioms DotsExact.broad_compare
#print axioms DotsExact.full_of_broad_test
