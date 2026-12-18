import ReceiverSplitUnit
import ReceiverSplitGauss
import Mathlib.LinearAlgebra.Lagrange

/-! RR39. Integral descent without a choice of local reciprocity
identification. A finite rational shift law gives a simultaneous
interpolation polynomial over Q₂, even after taking honest limits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Ray
open Tate Filter AstraSelmer G5.AstraFrob IntermediateField
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology

local notation "K₂" => ℂ_[2]
variable {n p:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {v:cutGroup χ→M n} {x y:M n→AA} {X Y:M n→K₂}

def Moving (v:cutGroup χ→M n) (x:M n→AA) :=
  ∀g:cutGroup χ,∀t, g.val (x t)=x (t+v g)

def Row (ρ:AA→+*K₂) (v:cutGroup χ→M n) (X:M n→K₂) :=
  ∃ f:ℕ→M n→AA,(∀k,Moving v (f k)) ∧
    ∀t,Tendsto (fun k=>ρ (f k t)) atTop (𝓝 (X t))

theorem Moving.row (h:Moving v x) (ρ:AA→+*K₂) : Row ρ v (ρ ∘ x) :=
  ⟨fun _=>x, fun _=>h, fun _=>tendsto_const_nhds⟩

theorem Row.sub (h:Row ρ v X) (k:Row ρ v Y) : Row ρ v (fun t=>X t-Y t) := by
  obtain ⟨f,hf,h₀⟩ := h
  obtain ⟨g,hg,h₁⟩ := k
  refine ⟨fun j t=>f j t-g j t,fun j γ t=>by rw [map_sub,hf j γ,hg j γ],fun t=>?_⟩
  simp only [map_sub]
  exact (h₀ t).sub (h₁ t)

theorem Row.mul (h:Row ρ v X) (k:Row ρ v Y) : Row ρ v (fun t=>X t*Y t) := by
  obtain ⟨f,hf,h₀⟩ := h
  obtain ⟨g,hg,h₁⟩ := k
  refine ⟨fun j t=>f j t*g j t,fun j γ t=>by rw [map_mul,hf j γ,hg j γ],fun t=>?_⟩
  simp only [map_mul]
  exact (h₀ t).mul (h₁ t)

theorem Row.turn (h:Row ρ v X) (s:M n) : Row ρ v (fun t=>X (t+s)) := by
  obtain ⟨f,hf,h₀⟩ := h
  exact ⟨fun j t=>f j (t+s),fun j γ t=>by rw [hf j γ,add_right_comm],fun t=>h₀ _⟩

theorem Row.delta (h:Row ρ v X) (k:ℕ) : Row ρ v (iterGap k X) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterGap,Function.iterate_succ_apply']
    exact (ih.turn 1).sub ih

def derivRow {F:Type} [Field F] {J:Type} [Fintype J] [DecidableEq J] (f:J→F) (t:J) :=
  ∏ u ∈ Finset.univ.erase t, (f t-f u)

theorem Moving.derivRow (h:Moving v x) : Moving v (Ray.derivRow x) := by
  intro g t
  unfold Ray.derivRow
  rw [map_prod]
  refine Finset.prod_bij (fun u _=>u+v g) ?_ ?_ ?_ ?_
  · intro u hu
    simpa only [Finset.mem_erase,Finset.mem_univ,ne_eq,add_left_inj] using hu
  · intro a ha b hb hab
    exact add_right_cancel hab
  · intro b hb
    refine ⟨b-v g,?_,sub_add_cancel _ _⟩
    simpa only [Finset.mem_erase,Finset.mem_univ,ne_eq,sub_eq_iff_eq_add] using hb
  · intro i _
    rw [map_sub,h g,h g]

theorem Row.derivRow (h:Row ρ v X) : Row ρ v (Ray.derivRow X) := by
  obtain ⟨f,hf,h₀⟩ := h
  refine ⟨fun j=>Ray.derivRow (f j),fun j=>(hf j).derivRow,fun t=>?_⟩
  simp only [Ray.derivRow,map_prod,map_sub]
  exact tendsto_finsetProd _ (fun i _=>(h₀ t).sub (h₀ i))

def chartPoly {F:Type} [Field F] (x y:M n→F) :=
  Lagrange.interpolate Finset.univ x y

def RationalChart (X Y:M n→K₂) :=
  ∀j,(chartPoly X Y).coeff j ∈ Set.range (algebraMap ℚ_[2] K₂)

open Polynomial

theorem chart_unique {F E:Type} [Field F] [Field E] (x y:M n→F) (hx:Function.Injective x)
    (x' y':M n→E) (hx':Function.Injective x') (σ:M n≃M n) (φ:F→+*E)
    (h₀:∀t,φ (x t)=x' (σ t)) (h₁:∀t,φ (y t)=y' (σ t)) :
    (chartPoly x y).map φ=chartPoly x' y' := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hx'.injOn
    (lt_of_le_of_lt Polynomial.degree_map_le (Lagrange.degree_interpolate_lt y hx.injOn))
    (Lagrange.degree_interpolate_lt y' hx'.injOn) ?_
  intro t ht
  obtain ⟨u,rfl⟩ := σ.surjective t
  rw [chartPoly,chartPoly,Lagrange.eval_interpolate_at_node _ hx'.injOn ht,
    ← h₀,eval_map,eval₂_at_apply,Lagrange.eval_interpolate_at_node _ hx.injOn
      (Finset.mem_univ _),h₁]

theorem Moving.chart (hx:Moving v x) (hy:Moving v y)
    (hi:Function.Injective x) (hd:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) :
    RationalChart (ρ ∘ x) (ρ ∘ y) := by
  intro i
  have hh : (chartPoly x y).coeff i ∈ cutField χ := by
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    let γ:cutGroup χ:=⟨g,hg⟩
    have he := chart_unique x y hi x y hi (Equiv.addRight (v γ))
      g.toRingHom (hx γ) (hy γ)
    have h := congrArg (fun P:Polynomial AA=>P.coeff i) he
    simp only [coeff_map] at h
    exact h
  rw [←chart_unique x y hi (ρ ∘ x) (ρ ∘ y) (ρ.injective.comp hi) (Equiv.refl _) ρ
      (fun _=>rfl) (fun _=>rfl),coeff_map]
  exact cut_dyadic hd hs hh

theorem Row.chart (hy:Row ρ v Y) (hx:Moving v x)
    (hi:Function.Injective x) (hd:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) :
    RationalChart (ρ ∘ x) Y := by
  intro i
  obtain ⟨f,hf,h₀⟩ := hy
  have ht : Tendsto (fun k=>(chartPoly (ρ ∘ x) (ρ ∘ f k)).coeff i)
      atTop (𝓝 ((chartPoly (ρ ∘ x) Y).coeff i)) := by
    simp only [chartPoly,Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,Function.comp_apply]
    exact tendsto_finsetSum _ (fun j _=>(h₀ j).mul_const _)
  exact dyadic_closed.mem_of_tendsto ht (Eventually.of_forall fun k=>hx.chart (hf k) hi hd hs i)

#print axioms Moving.derivRow
#print axioms Row.delta
#print axioms Row.derivRow
#print axioms Moving.chart
#print axioms Row.chart
end DotsCurve.Center.Receiver.CM.AxisPair.Ray