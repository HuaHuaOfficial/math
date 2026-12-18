import DotsWeightApprox

/-! CP244. Passing weighted comparison to a compact integral
coefficient ring first, then specializing. No topology on any
height-one field or localized DVR is assumed. -/
noncomputable section
namespace DotsCurve.Inert
open Evaluation Matrix Filter
open scoped Classical Topology

variable {I R : Type*} [CommRing R] [TopologicalSpace R] [CompactSpace R]
    {u : Ultrafilter I} {a : I → ℕ} {c : ℕ} {x y : I → V R} {A : I → M R}

def limMat (u : Ultrafilter I) (A : I → M R) : M R :=
  Matrix.of fun i j => atU u (fun t => A t i j)

def limVec (u : Ultrafilter I) (x : I → V R) : V R :=
  fun i => atU u (fun t => x t i)

variable [IsTopologicalRing R] [T2Space R]

theorem vanishes {z : I → R} {r : R} (hz : Tendsto z (u:Filter I) (𝓝 r))
    (h₂ : Tendsto (fun i : ℕ => (2:R)^i) atTop (𝓝 0))
    (ha : Tendsto a (u:Filter I) atTop) (he : ∀ i, (2:R)^(a i) ∣ z i) : r=0 := by
  choose f hf using he
  have h := (h₂.comp ha).mul (toU u f)
  rw [zero_mul] at h
  exact tendsto_nhds_unique hz (h.congr fun i => (hf i).symm)

theorem Approx.limit (h₂ : Tendsto (fun i : ℕ => (2:R)^i) atTop (𝓝 0))
    (ha : Tendsto a (u:Filter I) atTop) (h : ∀ i, Approx (a i) c (A i) (x i) (y i)) :
    limMat u A *ᵥ limVec u x = (c:R) • limVec u y := by
  ext i
  apply sub_eq_zero.mp
  refine vanishes (z:=fun t => (A t *ᵥ x t) i - (c:R)*y t i) ?_ h₂ ha fun t => h t i
  simp only [limMat,limVec,mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply,
    Pi.smul_apply,smul_eq_mul]
  exact (((toU u (fun t => A t i 0)).mul (toU u (fun t => x t 0))).add
    ((toU u (fun t => A t i 1)).mul (toU u (fun t => x t 1)))).sub
      (tendsto_const_nhds.mul (toU u (fun t => y t i)))

open PowerSeries
open scoped PowerSeries.WithPiTopology
theorem two_small :
    Tendsto (fun n : ℕ => (2:IntegralSheet)^n) atTop (𝓝 0) := by
  have hp : ‖(2:ℤ_[2])‖ < 1 := by
    have h := PadicInt.norm_p (p:=2)
    norm_num at h
    rw [h]
    norm_num
  have ht : Tendsto (fun n : ℕ => (2:ℤ_[2])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hp
  have ct := (WithPiTopology.continuous_C (R:=PowerSeries ℤ_[2])).comp
    (WithPiTopology.continuous_C (R:=ℤ_[2]))
  simpa only [Function.comp_def,map_pow,map_ofNat,map_zero] using (ct.tendsto 0).comp ht

end DotsCurve.Inert
#print axioms DotsCurve.Inert.Approx.limit
#print axioms DotsCurve.Inert.two_small
