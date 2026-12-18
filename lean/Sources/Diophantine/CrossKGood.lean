import DotsCrossKSign
import DotsCmdNest

/-! Unramified halving for a split cubic at every odd good place.
The denominator is a point coordinate, not an arbitrary square root in
the algebraic closure; hence the proof also applies to a geometric
primitive whose double is merely inertia-fixed. -/
noncomputable section
set_option maxHeartbeats 1300000
namespace DotsLift.CrossPrime.Triad
open DotsCurve (adjusted)
open AstraSelmer (Γ Ω ι sign_one emb_zero)
open G5.CTSk WeierstrassCurve
open DotsWeil.FixedOdd.Node (no_inertial_flip)
open scoped Classical

private theorem farther {K : Type} [NormedField K] [IsUltrametricDist K] {u v : K}
    (h : ‖v‖<‖u‖) : ‖u-v‖=‖u‖ := by
  have hx := IsUltrametricDist.norm_add_le_max u (-v)
  have hy := IsUltrametricDist.norm_add_le_max (u-v) v
  rw [←sub_eq_add_neg,norm_neg,max_eq_left h.le] at hx
  rw [sub_add_cancel] at hy
  exact hx.antisymm (not_lt.mp (fun e => (max_lt e h).not_ge hy))

variable {p : ℕ} [Fact p.Prime] {g : Γ ℚ_[p]}
    (ho : p≠2) (hi : ∀ z : PadicAlgCl p, ‖z‖≤1 → ‖g z-z‖<1)
include ho hi

theorem no_flip_square {r w : PadicAlgCl p} (hs : g (r^2)=r^2)
    (hw : g w=w) (h : ‖w‖=‖r‖) : g r=r := by
  by_cases hr : r=0
  · rw [hr,map_zero]
  rw [map_pow] at hs
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (no_inertial_flip ho hi h hr hw)

private theorem affine_fixed {x y U V c r : PadicAlgCl p}
    (hu : ‖U‖=1) (hv : ‖V‖=1) (hc : ‖c‖=1) (hgc : g c=c)
    (hx : g x=x) (hy : g y=y) (he : y^2=x*(x-U)*(x-V))
    (hr : r^2=adjusted c x) : g r=r := by
  have hs : g (r^2)=r^2 := by rw [hr]; unfold adjusted; split <;> assumption
  by_cases hz : x=0
  · rw [adjusted,ite_eq_left hz] at hr
    apply no_flip_square ho hi hs (map_one g)
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [norm_one,one_pow,←norm_pow,hr,hc]
  rw [adjusted,ite_eq_right hz] at hr
  have ht := congrArg norm he
  rw [norm_pow,norm_mul,norm_mul] at ht
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · rw [norm_sub_rev x U,farther (h.trans_eq hu.symm),norm_sub_rev x V,
      farther (h.trans_eq hv.symm),hu,hv,mul_one,mul_one] at ht
    apply no_flip_square ho hi hs hy
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [ht,←norm_pow,hr]
  · apply no_flip_square ho hi hs (map_one g)
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [norm_one,one_pow,←norm_pow,hr,h]
  · rw [farther (hu.trans_lt h),farther (hv.trans_lt h)] at ht
    have hf : g (y/x)=y/x := by rw [map_div₀,hy,hx]
    apply no_flip_square ho hi hs hf
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0)).mp
    rw [norm_div,div_pow,ht,←norm_pow r,hr]
    exact (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).mpr (by ring)

variable {A B : ℚ_[p]}
    (hA : ‖A‖=1) (hB : ‖B‖=1) (hD : ‖A-B‖=1)
include hA hB hD

private theorem pair_fixed {T : Geom A B} (ht : act (stable A B) g T=T)
    {r s : PadicAlgCl p} (h : r^2=(pair T).1 ∧ s^2=(pair T).2) :
    g r=r ∧ g s=s := by
  cases T with
  | zero =>
    have hu (w : PadicAlgCl p) (hw : w^2=1) : g w=w := by
      rcases sq_eq_one_iff.mp hw with h|h <;> rw [h] <;> simp
    exact ⟨hu r h.1,hu s h.2⟩
  | some x y he =>
    erw [act_some,Affine.Point.some.injEq] at ht
    have hf := equation.mp he.1
    have ha : ‖(ι ℚ_[p] A : PadicAlgCl p)‖=1 := (PadicAlgCl.norm_extends p A).trans hA
    have hb : ‖(ι ℚ_[p] B : PadicAlgCl p)‖=1 := (PadicAlgCl.norm_extends p B).trans hB
    have hd : ‖(ι ℚ_[p] A : PadicAlgCl p)-ι ℚ_[p] B‖=1 := by
      rw [←map_sub]; exact (PadicAlgCl.norm_extends p (A-B)).trans hD
    constructor
    · refine affine_fixed ho hi ha hb (c:=ι ℚ_[p] A*ι ℚ_[p] B)
        ?_ ?_ ht.1 ht.2 hf h.1
      · rw [norm_mul,ha,hb,one_mul]
      · rw [map_mul,g.commutes A,g.commutes B]
    · refine affine_fixed ho hi (U:=-ι ℚ_[p] A) (V:=ι ℚ_[p] B-ι ℚ_[p] A)
        (c:=ι ℚ_[p] A*(ι ℚ_[p] A-ι ℚ_[p] B)) (x:=x-ι ℚ_[p] A)
        ?_ ?_ ?_ ?_ ?_ ht.2 ?_ h.2
      · rw [norm_neg,ha]
      · rw [norm_sub_rev,hd]
      · rw [norm_mul,ha,hd,one_mul]
      · rw [map_mul,map_sub,g.commutes A,g.commutes B]
      · rw [map_sub,ht.1,g.commutes A]
      · rw [hf]; ring

theorem fixed_half (R : Geom A B) (hs : act (stable A B) g (R+R)=R+R) :
    act (stable A B) g R=R := by
  have ha : A≠0 := by intro h;rw [h,norm_zero] at hA;exact zero_ne_one hA
  have hb : B≠0 := by intro h;rw [h,norm_zero] at hB;exact zero_ne_one hB
  have hab : A≠B := by intro h;rw [h,sub_self,norm_zero] at hD;exact zero_ne_one hD
  obtain ⟨hf,hf'⟩ := pair_fixed ho hi hA hB hD hs (roots_sq R)
  have he := roots_action_iff ha hb hab R g hs 1 1
  rw [geomTor,tor11,add_zero,sign_one,one_mul,one_mul] at he
  exact he.mpr ⟨hf,hf'⟩

theorem fixed_dyadic (n : ℕ) (R : Geom A B)
    (hs : act (stable A B) g ((2:ℕ)^n • R)=(2:ℕ)^n • R) :
    act (stable A B) g R=R := by
  induction n generalizing R with
  | zero => simpa only [pow_zero,one_smul] using hs
  | succ n ih =>
    rw [pow_succ,mul_smul,two_nsmul] at hs
    exact fixed_half ho hi hA hB hD R (ih (R+R) hs)

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.no_flip_square
#print axioms DotsLift.CrossPrime.Triad.fixed_half
#print axioms DotsLift.CrossPrime.Triad.fixed_dyadic
