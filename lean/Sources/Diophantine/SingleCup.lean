import DotsTowerBit

/-! Explicit descent through one quadratic step. After a suitable
continuous change of representative the obstruction is exactly a
single cup product on the larger subgroup, not a sum of symbols. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology

variable {H : Subgroup G} {q : G → Scalar} {c : Function2}
    {s : G} {b : G → Scalar}

theorem bit_dichotomy (x : Scalar) : x=0 ∨ x=1 := by
  fin_cases x
  · left; rfl
  right; rfl

def extendSection (q : G → Scalar) (s : G) (c : Function2) (b : G → Scalar) :
    G → Scalar := fun σ =>
  if q σ=0 then b σ else b (σ*s⁻¹)-c (σ*s⁻¹) s

theorem extend_lc (hq : IsBit H q) (s : G) (hc : CentralTwo c) (hb : Loc b) :
    Loc (extendSection q s c b) := by
  intro σ
  have hm : Continuous (fun x : G => x*s⁻¹) := by fun_prop
  filter_upwards [hq.1 σ,hb σ,hb.pre hm σ,central_pre hc hm (continuous_const (y:=s)) σ]
    with τ hq' e f g
  unfold extendSection
  rw [hq',e,f,g]

theorem bit_coset (hq : IsBit H q) (hs : s∈H) (hq1 : q s=1)
    {τ : G} (hτ : τ∈H) (ht : q τ≠0) : τ*s⁻¹∈cut hq := by
  refine ⟨H.mul_mem hτ (H.inv_mem hs),?_⟩
  rw [hq.2 _ hτ _ (H.inv_mem hs),hq.inv hs,hq1,(bit_dichotomy _).resolve_left ht,
    add_neg_cancel]

theorem adjust_zero (hq : IsBit H q) (hs : s∈H) (hq1 : q s=1)
    (hc : CentralTwo c)
    (he : ∀ σ ∈ cut hq, ∀ τ ∈ cut hq, c σ τ=b σ+b τ-b (σ*τ))
    {σ τ : G} (hσ : σ∈cut hq) (hτ : τ∈H) :
    adjust c (extendSection q s c b) σ τ=0 := by
  unfold adjust extendSection
  rw [ite_eq_left hσ.2,hq.2 _ hσ.1 _ hτ,hσ.2,zero_add]
  by_cases ht : q τ=0
  · rw [ite_eq_left ht,ite_eq_left ht,he σ hσ τ ⟨hτ,ht⟩,sub_self]
  rw [ite_eq_right ht,ite_eq_right ht,mul_assoc]
  have hh := he σ hσ (τ*s⁻¹) (bit_coset hq hs hq1 hτ ht)
  have eq := hc.2 σ (τ*s⁻¹) s
  rw [inv_mul_cancel_right] at eq
  linear_combination hh-eq

theorem single_symbol (hq : IsBit H q) (hs : s∈H) (hq1 : q s=1)
    (hc : CentralTwo c)
    (hz : ∀ σ ∈ cut hq, ∀ τ ∈ H, c σ τ=0) :
    IsBit H (c s) ∧ ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=Cup q (c s) σ τ := by
  have he (σ : G) (hσ : σ∈H) (τ : G) (hτ : τ∈H) : c σ τ=q σ*c s τ := by
    by_cases hq0 : q σ=0
    · rw [hz _ ⟨hσ,hq0⟩ _ hτ,hq0,zero_mul]
    have hh := bit_coset hq hs hq1 hσ hq0
    have hh' := hc.2 (σ*s⁻¹) s τ
    rw [hz _ hh _ hs,hz _ hh _ (H.mul_mem hs hτ),inv_mul_cancel_right,zero_add,add_zero] at hh'
    rw [(bit_dichotomy _).resolve_left hq0,one_mul,hh']
  refine ⟨⟨central_pre hc (continuous_const (y:=s)) continuous_id,?_⟩,he⟩
  intro σ hσ τ hτ
  have ht := hc.2 s σ τ
  rw [he _ (H.mul_mem hs hσ) _ hτ,he _ hσ _ hτ,hq.2 _ hs _ hσ,hq1] at ht
  linear_combination -ht

end DotsCurve.Tower
#print axioms DotsCurve.Tower.adjust_zero
#print axioms DotsCurve.Tower.single_symbol
