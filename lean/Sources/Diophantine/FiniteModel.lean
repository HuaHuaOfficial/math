import DotsRows

/-! CP256a. Limiting the degree-zero and degree-one identities from
a sequence of finite global models over the genuine compact sheet. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix Filter
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet

variable {I A B J G : Type*} {u : Ultrafilter I}

theorem tends_mul {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype B] {x : I → Matrix A B R}
    {y : I → Matrix B J R} {X : Matrix A B R}
    {Y : Matrix B J R} (hx : Tendsto x (u:Filter I) (𝓝 X))
    (hy : Tendsto y (u:Filter I) (𝓝 Y)) :
    Tendsto (fun i => x i * y i) (u:Filter I) (𝓝 (X*Y)) :=
  ((show Continuous (fun t : Matrix A B R × Matrix B J R =>
      t.1*t.2) from continuous_fst.matrix_mul continuous_snd).tendsto (X,Y)).comp
    (hx.prodMk_nhds hy)

variable [Fintype A] [Fintype B] [Group G]

structure FiniteModel (u : Ultrafilter I) (G A B : Type*)
    [Group G] [Fintype A] [Fintype B] (ρ : I → G → M IntegralSheet) where
  d₀ : I → Matrix A (Fin 2) IntegralSheet
  d₁ : I → Matrix B A IntegralSheet
  e : I → G → Matrix (Fin 2) A IntegralSheet
  h : I → G → G → Matrix (Fin 2) B IntegralSheet
  sep : ∀ᶠ i in (u:Filter I), Separates (e i)
  degree_zero : ∀ x : I → G, ModEqAt u (fun i => e i (x i)*d₀ i)
    (fun i => ρ i (x i)-1)
  degree_one : ∀ x y : I → G, ModEqAt u (fun i => e i (x i*y i))
    (fun i => e i (x i)+ρ i (x i)*e i (y i)+h i (x i) (y i)*d₁ i)

namespace FiniteModel
variable {ρ : I → G → M IntegralSheet} (f : FiniteModel u G A B ρ)

def action (u : Ultrafilter I) (ρ : I → G → M IntegralSheet) (x : I → G) :=
  matrixAt u fun i => ρ i (x i)

theorem zero (x : I → G) :
    entries u f.e x * matrixAt u f.d₀ = action u ρ x - 1 :=
  (f.degree_zero x).equal (tends_mul (matrixAt_tendsto u _) (matrixAt_tendsto u _))
    ((matrixAt_tendsto u _).sub tendsto_const_nhds)

theorem one (x y : I → G) :
    entries u f.e (x*y)=entries u f.e x+action u ρ x * entries u f.e y+
      matrixAt u (fun i => f.h i (x i) (y i))*matrixAt u f.d₁ :=
  (f.degree_one x y).equal (matrixAt_tendsto u _)
    (((matrixAt_tendsto u _).add (tends_mul (matrixAt_tendsto u _) (matrixAt_tendsto u _))).add
      (tends_mul (matrixAt_tendsto u _) (matrixAt_tendsto u _)))

variable {k : Type*} [Field k] {π : IntegralSheet →+* k}
    {T : (I → G) →* M k} {w : A → k}

theorem cross (ha : ∀ x, (action u ρ x).map π=T x)
    (hw : (matrixAt u f.d₁).map π *ᵥ w=0) :
    Cross T (read (entries u f.e) π w) := by
  apply read_cross _ hw
  intro x y
  refine ⟨(matrixAt u (fun i => f.h i (x i) (y i))).map π,?_⟩
  rw [f.one,Matrix.map_add π (map_add π),Matrix.map_add π (map_add π),
    Matrix.map_mul,Matrix.map_mul,ha]

theorem boundary [DecidableEq A] (ha : ∀ x, (action u ρ x).map π=T x) :
    Boundary T (read (entries u f.e) π w) ↔ ∃ v, (matrixAt u f.d₀).map π *ᵥ v=w := by
  apply (separates_entries u f.e f.sep).boundary_iff
  intro x
  rw [←Matrix.map_mul,f.zero,←RingHom.mapMatrix_apply,map_sub,map_one,RingHom.mapMatrix_apply,ha]

end FiniteModel
end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.FiniteModel.cross
#print axioms DotsCurve.Evaluation.FiniteModel.boundary

/-! CP256b. The same coefficient action as weighted transfer, hence
the same two-Tate × anticyclotomic twist used in prime selection. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet na_sheet

variable {χ : Quad ℚ} {m : ℚ} {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {d : ∀ i, J i → S} {k : Type*} [Field k] {n : ℕ}

def stage (U : Axes (Geom m)) (Δ : ∀ i, Distribution χ (J i)) (d : ∀ i, J i → S)
    (i : I) (g : cutGroup χ) : M S :=
  d i ((Δ i).π g) • (overCut U χ g).map coeff

theorem at_stage (U : Axes (Geom m)) (Δ : ∀ i, Distribution χ (J i))
    (h : Compatible u d) (x : I → cutGroup χ) :
    FiniteModel.action u (stage U Δ d) x =
      h.family (fun i => (Δ i).π (x i)) •
       (TateImage.limit u (overCut U χ) x).map coeff := by
  apply tendsto_nhds_unique (matrixAt_tendsto u _)
  have hw : Tendsto (fun i => d i ((Δ i).π (x i))) (u:Filter I)
      (𝓝 (h.family (fun i => (Δ i).π (x i)))) := toU u _
  have hc : Continuous (fun y : T => y.map coeff) := continuous_id.matrix_map coeff_cont
  exact hw.smul ((hc.tendsto _).comp (ultra_tendsto u (fun i => overCut U χ (x i))))

theorem at_twist (U : Axes (Geom m)) (Δ : ∀ i, Distribution χ (J i))
    (h : Compatible u d) (π : ArithmeticFiber n →+* k) (x : I → cutGroup χ) :
    (FiniteModel.action u (stage U Δ d) x).map (atHeight π) =
      twist (TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)))
        (coeffTo π) (TateImage.limit u (overCut U χ)) x := by
  rw [at_stage U Δ h,twist_apply]
  have hs : TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)) x=
      atHeight π (h.family (fun i => (Δ i).π (x i))) := rfl
  apply Matrix.ext
  intro i j
  have he (a : ℤ_[2]) : atHeight π (coeff a)=coeffTo π a := height_coeff π a
  simp only [map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,he,hs,RingHom.mapMatrix_apply]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.at_twist
