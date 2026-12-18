import DotsCTFrobModel
import Mathlib.Topology.MetricSpace.Contracting

/-!
# True points above every small parameter in the same field

Over the image of any complete field, the auxiliary cubic coordinate w
is obtained by contraction. No arbitrary choice of a square root, no
enlargement of the local field, and no appeal to a formal group axiom.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open CM.Tate (two_norm add_norm_le sub_norm_le)
open scoped Classical NNReal
local notation "C" => ℂ_[2]
variable {F:Type*} [Field F] {κ:F→+*C} {m:C}

def inside (κ:F→+*C) (r:ℝ) : Set C := {z|z∈Set.range κ ∧ ‖z‖≤r}

theorem contract (hc:IsClosed (Set.range κ)) {r:ℝ} (hr:0≤r)
    (R:C→C→Prop) (he:∀x∈inside κ r,∃y∈inside κ r,R x y)
    (h:∀x∈inside κ r,∀u∈inside κ r,∀y v,R x y→R u v→‖y-v‖≤‖x-u‖/2) :
    ∃x∈inside κ r,R x x := by
  have hc' : IsClosed (inside κ r) := hc.inter (isClosed_le continuous_norm continuous_const)
  let S:=inside κ r
  let : CompleteSpace S := hc'.isComplete.completeSpace_coe
  let : Nonempty S := ⟨⟨0,⟨0,map_zero _⟩,by rwa [norm_zero]⟩⟩
  have pick (x:S) : ∃y:S,R x y := by
    obtain ⟨y,hy,hxy⟩:=he x x.property
    exact ⟨⟨y,hy⟩,hxy⟩
  choose f hf using pick
  have H:ContractingWith (1/2:ℝ≥0) f:=by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x u
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    have hz:=h x x.property u u.property _ _ (hf x) (hf u)
    push_cast
    linarith
  let x:=H.fixedPoint f
  have hh:f x=x:=H.fixedPoint_isFixedPt
  exact ⟨x,x.property,by simpa only [hh] using hf x⟩

def cubic (d s w:C) := s^3 + 2*s*w + d*(s^2*w+s*w^2)

theorem cubic_lip {d s x y:C} (hd:‖d‖≤1/4) (hs:‖s‖≤1)
    (hx:‖x‖≤1) (hy:‖y‖≤1) :
    ‖cubic d s x-cubic d s y‖≤‖x-y‖/2 := by
  have he:cubic d s x-cubic d s y=(2*s+d*(s^2+s*(x+y)))*(x-y):=by
    unfold cubic;ring
  rw [he]
  have ht:‖2*s+d*(s^2+s*(x+y))‖≤1/2:=add_norm_le (small2 hs)
    (mul_unit (hd.trans (by norm_num))
      (add_norm_le (by rw [sq];exact mul_unit hs hs) (mul_unit hs (add_norm_le hx hy))))
  exact (mul_limit ht (le_refl ‖x-y‖)).trans (by linarith)

theorem cubic_sol (hc:IsClosed (Set.range κ)) {d s:F}
    (hd:‖κ d‖≤1/4) (hs:‖κ s‖≤1) :
    ∃w:F,‖κ w‖≤1 ∧ DiskEq (κ d) (κ s) (κ w) := by
  let R:C→C→Prop:=fun x y=>y=cubic (κ d) (κ s) x
  have he (x:C) (hx:x∈inside κ 1) : ∃y∈inside κ 1,R x y := by
    refine ⟨cubic (κ d) (κ s) x,⟨?_,?_⟩,rfl⟩
    · obtain ⟨y,rfl⟩:=hx.1
      exact ⟨s^3+2*s*y+d*(s^2*y+s*y^2),by simp only [cubic,map_add,map_mul,map_pow,map_ofNat]⟩
    have h:=hx.2
    unfold cubic
    exact add_norm_le (add_norm_le (by rw [pow_succ,sq];exact mul_unit (mul_unit hs hs) hs)
      (mul_unit ((small2 hs).trans (by norm_num)) h))
      (unit_mul (hd.trans (by norm_num)) (add_norm_le
        (by rw [sq];exact mul_unit (mul_unit hs hs) h)
        (by rw [sq];exact mul_unit hs (mul_unit h h))))
  obtain ⟨x,⟨⟨w,rfl⟩,hx⟩,hw⟩:=contract hc (by norm_num) R he
    (fun x hx y hy a b ha hb=>by
      unfold R at ha hb
      rw [ha,hb]
      exact cubic_lip hd hs hx.2 hy.2)
  exact ⟨w,hx,hw⟩

theorem parametric (hc:IsClosed (Set.range κ)) (hm:m≠0) (hl:m≠1)
    (hd:‖1-m‖≤1/4) {d:F} (hκ:κ d=m) {z:C} (hz:z∈inside κ (1/2)) :
    ∃P:Points d,ball (1/2) (pointHom κ hκ P) ∧ spot (pointHom κ hκ P)=z := by
  obtain ⟨⟨s,rfl⟩,hs⟩:=hz
  by_cases h₀:κ s=0
  · exact ⟨0,by rw [map_zero];exact zero_in (by norm_num),
      by rw [map_zero,h₀];rfl⟩
  obtain ⟨w,hw,H⟩:=cubic_sol hc (d:=1-d) (by rw [map_sub,map_one,hκ];exact hd)
      (hs.trans (by norm_num))
  rw [map_sub,map_one,hκ] at H
  have hW:κ w≠0:=by
    intro he
    have hv : (κ s)^3=0:=by
      unfold DiskEq at H
      simpa only [he,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using H.symm
    exact pow_ne_zero 3 h₀ hv
  let x:=1+s/w
  let y:=(s-1)/w
  have hp:(E m).Nonsingular (κ x) (κ y) := by
    rw [smooth hm hl]
    unfold x y
    simp only [map_div₀,map_sub,map_one,map_add,add_sub_cancel_left]
    unfold DiskEq at H
    field_simp
    linear_combination H
  have ch:Chart (κ x-1) (κ y-(κ x-1)) (κ s) (κ w):=by
    unfold x y
    simp only [map_div₀,map_sub,map_one,map_add,add_sub_cancel_left]
    constructor <;> field_simp
    ring
  obtain ⟨h₁,h₂⟩:=of_chart hp ch hw
  refine ⟨.some x y ((nonsingular_map κ hκ _ _).mp hp),⟨h₁,?_⟩,h₂⟩
  exact (congrArg norm h₂).trans_le hs

theorem spot_mem {d:F} (hκ:κ d=m) (P:Points d) :
    spot (pointHom κ hκ P) ∈ Set.range κ := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    refine ⟨-(x-1)/(y-(x-1)),?_⟩
    simp only [map_div₀,map_neg,map_sub,map_one]
    rfl

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.contract
#print axioms DotsCT.LocalTwo.Unram.cubic_sol
#print axioms DotsCT.LocalTwo.Unram.parametric
#print axioms DotsCT.LocalTwo.Unram.spot_mem
end