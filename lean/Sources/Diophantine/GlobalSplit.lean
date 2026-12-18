import DotsRetain

/-! CP266. A genuine global degree-zero split for these samples:
the two integral commutator shears give E D₀ = 4 I over the
two-variable sheet, before inverting two. Thus degree zero at
every arithmetic-height localization is a split contractible pair. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Horizontal TateImage IsLocalRing Matrix
open Switch Switch.Cone
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsDomain R] [ValuationRing R]
    {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

open G5.AstraShear

variable {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}

theorem constant_action (h : Compatible u d) (x : cutGroup χ)
    (hx : x∈(commutator (cutGroup χ)).topologicalClosure) :
    FiniteModel.action u (stage U Δ d) (fun _ => x) = (overCut U χ x).map coeff := by
  have hn : (fun i => (Δ i).π x)=1 := by
    funext i
    exact (commutator (cutGroup χ)).topologicalClosure_minimal (comm_trivial (Δ i).π)
      ((Δ i).π.ker.isClosed_of_isOpen (Δ i).openKer) hx
  rw [at_stage U Δ h,hn,map_one,one_smul,limit_const]

theorem four_split (base : Base m U χ τ) (h : Compatible u d)
    (f : FiniteModel u (cutGroup χ) A B (stage U Δ d)) :
    ∃ L : Matrix (Fin 2) A S, L * matrixAt u f.d₀=(4:S) • (1:M S) := by
  obtain ⟨x,hx,hX⟩ := base.full _ upper_test.1 upper_test.2
  obtain ⟨y,hy,hY⟩ := base.full _ lower_test.1 lower_test.2
  let X := entries u f.e (fun _ => x)
  let Y := entries u f.e (fun _ => y)
  have h₁ : X * matrixAt u f.d₀ = upper.map coeff - 1 := by
    rw [show X=entries u f.e (fun _ => x) from rfl,f.zero,constant_action h x hx,hX]
  have h₂ : Y * matrixAt u f.d₀ = lower.map coeff - 1 := by
    rw [show Y=entries u f.e (fun _ => y) from rfl,f.zero,constant_action h y hy,hY]
  refine ⟨Matrix.of ![Y 1,X 0],?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i
  · change (Y * matrixAt u f.d₀) 1 j=_
    rw [h₂]
    fin_cases j <;> norm_num [lower,Matrix.one_apply,map_ofNat]
  · change (X * matrixAt u f.d₀) 0 j=_
    rw [h₁]
    fin_cases j <;> norm_num [upper,Matrix.one_apply,map_ofNat]

omit [IsDomain R] [ValuationRing R] in
theorem height_split (base : Base m U χ τ) (h : Compatible u d)
    (f : FiniteModel u (cutGroup χ) A B (stage U Δ d)) (ξ : ArithmeticFiber n →+* R) :
    ∃ L : Matrix (Fin 2) A R, L * (matrixAt u f.d₀).map (ringHeight ξ)=1 := by
  obtain ⟨L,hL⟩ := four_split base h f
  have hu : IsUnit (4:R) := by
    convert (two_unit ξ).pow 2 using 1
    norm_num
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp hu
  refine ⟨r • L.map (ringHeight ξ),?_⟩
  have ht : ((4:S) • (1:M S)).map (ringHeight ξ)=(4:R) • (1:M R) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j <;> simp [hij,map_ofNat]
  rw [Matrix.smul_mul,←Matrix.map_mul,hL,ht,smul_smul,hr,one_smul]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.four_split
#print axioms DotsCurve.Derivative.Distribution.height_split