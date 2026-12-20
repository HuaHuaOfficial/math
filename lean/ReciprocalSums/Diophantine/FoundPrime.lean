import ReciprocalSums.DyadicPlaces.Fields

/-! Starting at a finite global cochain model, its relative
first differential, and a specialization-injective old kernel, the
arithmetic image argument produces a genuine fresh prime sequence.
Neither a pair of independent cocycles, a full rank witness nor a
Frobenius prime list is an assumption of the detection theorem. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Horizontal TateImage IsLocalRing Matrix
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsLocalRing R]
    {n : ℕ} {W : Type*} [AddCommGroup W] [Module (ResidueField R) W]

def columns (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (π : ArithmeticFiber n →+* ResidueField R) (ι : W →ₗ[ResidueField R] A → ResidueField R) :
    W →ₗ[ResidueField R] (I → cutGroup χ) → V (ResidueField R) :=
  (readLin (entries u f.e) (atHeight π)).comp ι

theorem detect_old (db : RealBase m U χ τ)
    {K : ℕ} {ε : ℚ} (s : Sample K ε m) (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField R)
    (h : Compatible u d)
    (ha : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    {r : ℕ} (hr : r+2 ≤ n)
    (hζ : ∃ x, TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)) x = ζAt π ^ (2^r))
    (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (hf : ∀ i, Continuous (f.e i))
    (ι : W →ₗ[ResidueField R] A → ResidueField R)
    (hc : ∀ w, (matrixAt u f.d₁).map (atHeight π) *ᵥ ι w=0)
    (hinj : ∀ w v, (matrixAt u f.d₀).map (atHeight π) *ᵥ v=ι w → w=0)
    (hd : 1<Module.finrank (ResidueField R) W) {z : W} (hz : z≠0) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ) (y : W),
      (∀ i, Counted U χ τ p (ν i+1) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i+1):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      wedge (columns f π ι z (atSquare χ γ)) (columns f π ι y (atSquare χ γ)) ≠ 0 := by
  let : ∀ i, TopologicalSpace (J i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (J i) := fun _ => ⟨rfl⟩
  let ρ := representation u π U (diagonal Δ) (h.evaluation (atHeight π))
  have he : ∀ x, (FiniteModel.action u (stage U Δ d) x).map (atHeight π)=ρ x :=
    at_twist U Δ h π
  have hz₀ (w : W) (hw : Boundary ρ (columns f π ι w)) : w=0 := by
    obtain ⟨v,hv⟩ := (f.boundary (w:=ι w) he).mp hw
    exact hinj w v hv
  have hcross (w : W) : Cross ρ (columns f π ι w) :=
    f.cross he (hc w)
  have hlim (w : W) : MatrixLimit u (coeffTo π) (columns f π ι w) :=
    read_limited u f.e hf π (ι w)
  obtain ⟨y,hy⟩ := accompany (ι:=columns f π ι) hz₀ hd hz
  obtain ⟨q,γ,hq,hf',hw⟩ := db.counted_detection s hp hχ u hν b π (h.evaluation (atHeight π))
    (diagonal_continuous Δ) (fun x => funext fun i => ha i x) hr hζ
    (hcross z) (hcross y) hy (hlim z) (hlim y)
  exact ⟨q,γ,y,hq,hf',hw⟩

end ReciprocalSums.EllipticCurves.Derivative.Distribution
/-! For the old square complex over a valuation ring the
chosen prime detects the actual old class integrally, not just
modulo the maximal ideal after arbitrarily choosing a nonzero class.
It also forces onto evaluation on the entire old residual kernel. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Horizontal TateImage IsLocalRing Matrix
open Switch Switch.Cone
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsDomain R] [ValuationRing R]
    {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

abbrev old (a : Datum N R) := (Matrix.toLin' (a.M.map (residue R))).ker

theorem detect_primitive (db : RealBase m U χ τ)
    {K : ℕ} {ε : ℚ} (s : Sample K ε m) (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField R)
    (h : Compatible u d)
    (ha : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    {r : ℕ} (hr : r+2 ≤ n)
    (hζ : ∃ x, TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)) x = ζAt π ^ (2^r))
    (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (hf : ∀ i, Continuous (f.e i))
    (a : Datum N R) (ι : old a →ₗ[ResidueField R] A → ResidueField R)
    (hc : ∀ w, (matrixAt u f.d₁).map (atHeight π) *ᵥ ι w=0)
    (hinj : ∀ w v, (matrixAt u f.d₀).map (atHeight π) *ᵥ v=ι w → w=0)
    (hd : 1<a.excess) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Counted U χ τ p (ν i+1) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i+1):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      ∀ F : Matrix (Fin 2) N R,
        (∀ w : old a, finiteEval (a.M.map (residue R)) (F.map (residue R)) w=
          columns f π ι w (atSquare χ γ)) →
        F *ᵥ a.y≠0 ∧ Function.Surjective (finiteEval (a.M.map (residue R)) (F.map (residue R))) := by
  obtain ⟨z⟩ := primitive_exists a
  obtain ⟨q,γ,y,hq,hf',hw⟩ :=
    detect_old db s hp hχ hν b π h ha hr hζ f hf ι hc hinj hd z.nonzero
  refine ⟨q,γ,hq,hf',?_⟩
  intro F he
  rw [←he,←he] at hw
  refine ⟨z.detect ?_,onto_of_wedge _ hw⟩
  intro hz
  apply hw
  rw [hz]
  simp [wedge]

end ReciprocalSums.EllipticCurves.Derivative.Distribution
