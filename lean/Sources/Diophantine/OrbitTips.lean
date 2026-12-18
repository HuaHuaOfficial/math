import DotsAnchorWings
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Joint real and 2-adic orbit: we use only the forward branch of the
ternary transformation. No p-adic normalization is imposed at infinity. -/
namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

def Tip (h : ℚ) (k : ℕ) : Prop :=
  ∃ y z : ℚ, Plane h 1 y z ∧ Val y 0 ∧ z ≠ 0 ∧ (k:ℤ) ≤ v z

theorem tips {h x y z : ℚ} (p : Plane h x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hv : v x = v y) (ht : v x < v z) (k : ℕ) : Tip h k := by
  have h₁ : Val (x/y) 0 :=
    ⟨div_ne_zero hx hy, (padicValRat.div hx hy).trans (sub_eq_zero.mpr hv)⟩
  have h₂ : Val (1:ℚ) 0 := ⟨one_ne_zero,padicValRat.one⟩
  have h₃ : Val (z/y) (v z - v y) := ⟨div_ne_zero hz hy,padicValRat.div hz hy⟩
  have h₄ : x/y ≠ 1 := fun e => hxy ((div_eq_one_iff_eq hy).mp e)
  have h₅ : Plane h (x/y) 1 (z/y) := by
    unfold Plane at *
    field_simp
    linarith
  have loop : ∀ n : ℕ, ∃ a b c : ℚ, ∃ D E : ℤ, Plane h a b c ∧ State a b c D E ∧ (n:ℤ) ≤ E := by
    intro n
    induction n with
    | zero =>
      exact ⟨x/y,1,z/y,v (x/y-1),v z - v y,h₅,
        ⟨h₁,h₂,h₃,⟨sub_ne_zero.mpr h₄,rfl⟩,unit_diff _ h₁ h₄,by omega⟩,by omega⟩
    | succ n ih =>
      obtain ⟨a,b,c,D,E,ha,hs,he⟩ := ih
      have hd := hs.hd
      exact ⟨_,_,_,_,_,ha.next,hs.step,by omega⟩
  obtain ⟨a,b,c,D,E,ha,hs,he⟩ := loop k
  have an := hs.hx.nz
  refine ⟨b/a,c/a,?_,⟨div_ne_zero hs.hy.nz an,?_⟩,div_ne_zero hs.hz.nz an,?_⟩
  · unfold Plane at ha ⊢
    field_simp
    linarith
  · change padicValRat 2 _ = 0
    rw [padicValRat.div hs.hy.nz an]
    exact sub_eq_zero.mpr (hs.hy.eq.trans hs.hx.eq.symm)
  · have hv : v (c/a) = v c - v a := padicValRat.div hs.hz.nz an
    rwa [hv,hs.hz.eq,hs.hx.eq,sub_zero]

abbrev K := ℚ_[2]
def projK (P : Tri ℚ) : Tri K := (P.1,P.2.1,P.2.2)
def tip0 : Tri K := (1,-1,0)

theorem tip_norm (x : ℚ) (hx : x ≠ 0) : ‖(x : K)‖ = (2:ℝ)^(-v x) := by
  have hn : (x : K) ≠ 0 := by exact_mod_cast hx
  simpa only [Padic.valuation_ratCast, Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation hn

theorem norm_unit (y : ℚ) (hy : Val y 0) : ‖(y : K)‖ = 1 := by
  rw [tip_norm y hy.nz,hy.eq,neg_zero,zpow_zero]

theorem tip_plane {h y z : ℚ} (hp : Plane h 1 y z) : form (h:K) (1,y,z) = 0 := by
  unfold form sum dual
  apply sub_eq_zero.mpr
  unfold Plane at hp
  dsimp only
  exact_mod_cast hp

theorem last_vanish {z : ℕ → ℚ} (hz : ∀ i, z i ≠ 0)
    (hv : ∀ i : ℕ, (i:ℤ) ≤ v (z i)) :
    Tendsto (fun i => (z i : K)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have decay : Tendsto (fun i : ℕ => ((2:ℝ)⁻¹)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) decay
  rw [tip_norm _ (hz i), inv_pow, ← zpow_natCast, ← zpow_neg]
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr (neg_le_neg (hv i))

theorem tip_only {h y : K} (hf : form h (1,y,0) = 0) (hy : ‖y‖ = 1) :
    y = -1 := by
  have hn : y ≠ 0 := by intro h; simp [h] at hy
  have h : (1+y)*y = 0 := by simpa [form,sum,dual] using hf
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact (mul_eq_zero.mp h).resolve_right hn)

theorem tip_pol {a b x y z : K} (ha : x+y+z=a) (hb : x*y+y*z+z*x=b*(x*y*z))
    (ha' : a ≠ 0) (hz : z ≠ 0) (hh : a*b ≠ 1) : pol (a*b) tip0 (x,y,z) ≠ 0 := by
  have h : (b*x*y+z)*pol (a*b) tip0 (x,y,z) = a*z*(a*b-1) := by
    subst a
    simp only [pol,dot,grad,coeff,tip0]
    linear_combination -(x+y+z)*b*hb
  intro hn
  rw [hn,mul_zero] at h
  exact mul_ne_zero (mul_ne_zero ha' hz) (sub_ne_zero.mpr hh) h.symm

#print axioms tips
#print axioms last_vanish
#print axioms tip_only
#print axioms tip_pol
end
end DotsLift.Chord.Live
