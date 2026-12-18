import DotsResidual

/-! CP255a. Field-valued linear combinations of global model cochains
automatically have compact integral matrix lifts. No lifting of their
coefficients back to the sheet is needed. -/
noncomputable section
namespace DotsCurve.Evaluation
open Horizontal Matrix Filter
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet

variable {G I k : Type*} [TopologicalSpace G] [Field k] {n : ℕ}
    {A : Type} [Fintype A]

def readLin (E : G → Matrix (Fin 2) A IntegralSheet) (π : IntegralSheet →+* k) :
    (A → k) →ₗ[k] G → V k where
  toFun w := read E π w
  map_add' _ _ := funext fun _ => mulVec_add _ _ _
  map_smul' _ _ := funext fun _ => mulVec_smul _ _ _

def rowsToVec (π : ArithmeticFiber n →+* k) (w : A → k) :
    ((Fin 2 × A) → IntegralSheet) →ₛₗ[atHeight π] V k where
  toFun v r := ∑ j, atHeight π (v (r,j)) * w j
  map_add' a b := by
    funext r
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    funext r
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

theorem read_limited (u : Ultrafilter I)
    (f : I → G → Matrix (Fin 2) A IntegralSheet) (hf : ∀ i, Continuous (f i))
    (π : ArithmeticFiber n →+* k) (w : A → k) :
    MatrixLimit u (coeffTo π) (read (entries u f) (atHeight π) w) := by
  let F (i : I) (g : G) (p : Fin 2 × A) := f i g p.1 p.2
  refine MatrixLimit.of_sheet π F (rowsToVec π w) (fun i => ?_) ?_
  · exact continuous_pi fun p =>
      (show Continuous (fun M : Matrix (Fin 2) A IntegralSheet => M p.1 p.2) by
        fun_prop).comp (hf i)
  intro x
  funext r
  have he (j : A) :
      (atU u (fun i => F i (x i))) (r,j)=entries u f x r j :=
    tendsto_nhds_unique (((continuous_apply (r,j)).tendsto _).comp
      (toU u (fun i => F i (x i)))) (toU u (fun i => f i (x i) r j))
  change (∑ j, atHeight π ((atU u (fun i => F i (x i))) (r,j)) * w j)=_
  simp only [he,read,mulVec,dotProduct,map_apply]

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.read_limited

/-! CP255b. Two matrix equations verified on finite quotients give
the true limiting chain equations. The matrix H is a cochain
evaluation of the differential, not a correction in the field. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix Filter Derivative.Distribution
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet na_sheet

variable {I A B J : Type*} {u : Ultrafilter I}

def matrixAt (u : Ultrafilter I) (x : I → Matrix A B IntegralSheet) : Matrix A B IntegralSheet :=
  Matrix.of fun r j => atU u fun i => x i r j

theorem matrixAt_tendsto (u : Ultrafilter I) (x : I → Matrix A B IntegralSheet) :
    Tendsto x (u:Filter I) (𝓝 (matrixAt u x)) := by
  change Tendsto (fun i r j => x i r j) (u:Filter I)
    (𝓝 (fun r j => atU u fun i => x i r j))
  exact tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun j => toU u _

def ModEqAt (u : Ultrafilter I) (x y : I → Matrix A B IntegralSheet) : Prop :=
  ∀ V : Ideal IntegralSheet, (V:Set IntegralSheet)∈𝓝 (0:IntegralSheet) →
    ∀ᶠ i in (u:Filter I), (x i).map (Ideal.Quotient.mk V)=(y i).map (Ideal.Quotient.mk V)

theorem ModEqAt.equal {x y : I → Matrix A B IntegralSheet} {X Y : Matrix A B IntegralSheet}
    (h : ModEqAt u x y) (hx : Tendsto x (u:Filter I) (𝓝 X)) (hy : Tendsto y (u:Filter I) (𝓝 Y)) :
    X=Y := by
  apply Matrix.ext
  intro r j
  have hc : Continuous (fun M : Matrix A B IntegralSheet => M r j) := by fun_prop
  apply sub_eq_zero.mp
  refine zero_of_quotients (((hc.tendsto _).comp hx).sub ((hc.tendsto _).comp hy)) ?_
  intro V hV
  filter_upwards [h V hV] with i hi
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun M => M r j) hi

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.ModEqAt.equal
