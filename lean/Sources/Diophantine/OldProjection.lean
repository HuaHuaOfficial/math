import DotsOddInertia

/-! CP262a. The local evaluation rows are fixed by the actual
finite global chain evaluations, at the selected Frobenius lift.
The DVR and residue maps are the same specialization, not independent
comparison variables. The old residual injectivity conditions only
involve the old global and cut matrices, before the new prime. -/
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

def ringHeight (ξ : ArithmeticFiber n →+* R) : S →+* R :=
  ξ.comp ((bounded _).comp (tame (specialize (two_mem two_adic_irreducible) n)))

def bar (ξ : ArithmeticFiber n →+* R) := (residue R).comp ξ

def projectOld (a : Datum N R) (P : Matrix A N R) :
    old a →ₗ[ResidueField R] A → ResidueField R :=
  (Matrix.toLin' (P.map (residue R))).comp (old a).subtype

def evaluationRow (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) (P : Matrix A N R) (x : I → cutGroup χ) :
    Matrix (Fin 2) N R :=
  (entries u f.e x).map (ringHeight ξ) * P

theorem row_mod (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) (a : Datum N R) (P : Matrix A N R)
    (x : I → cutGroup χ) (w : old a) :
    finiteEval (a.M.map (residue R)) ((evaluationRow f ξ P x).map (residue R)) w=
      columns f (bar ξ) (projectOld a P) w x := by
  change (evaluationRow f ξ P x).map (residue R) *ᵥ w.val = _
  rw [evaluationRow,Matrix.map_mul,←mulVec_mulVec]
  rfl

structure CutEmbedding (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) (a : Datum N R) (P : Matrix A N R) : Prop where
  lc : ∀ i, Continuous (f.e i)
  cycles : ∀ w, (matrixAt u f.d₁).map (atHeight (bar ξ)) *ᵥ projectOld a P w=0
  single : ∀ w v, (matrixAt u f.d₀).map (atHeight (bar ξ)) *ᵥ v=projectOld a P w → w=0

theorem CutEmbedding.select (db : RealBase m U χ τ)
    {K : ℕ} {ε : ℚ} (s : Sample K ε m) (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    {ξ : ArithmeticFiber n →+* R}
    (h : Compatible u d)
    (ha : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    {r : ℕ} (hr : r+2 ≤ n)
    (hζ : ∃ x, TateImage.weight (diagonal Δ) (h.evaluation (atHeight (bar ξ))) x =
      ζAt (bar ξ) ^ (2^r))
    {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}
    {a : Datum N R} {P : Matrix A N R} (e : CutEmbedding f ξ a P) (hd : 1<a.excess) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Counted U χ τ p (ν i+1) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i+1):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      (let F := evaluationRow f ξ P (atSquare χ γ)
       F *ᵥ a.y≠0 ∧ Function.Surjective (finiteEval (a.M.map (residue R)) (F.map (residue R)))) := by
  obtain ⟨q,γ,hq,hf,hw⟩ :=
    detect_primitive db s hp hχ hν b (bar ξ) h ha hr hζ f e.lc a (projectOld a P)
      e.cycles e.single hd
  exact ⟨q,γ,hq,hf,hw _ (row_mod f ξ a P _)⟩

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.CutEmbedding.select
/-! CP262b. Common specialization preserves the Frobenius reading
of an actual transfer class modulo a global coboundary. The
coboundary is allowed at the valuation ring level, not just after
reducing the old kernel. -/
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

variable {a b q : I → ℕ} {γ : I → Γ ℚ}

theorem finite_action (db : RealBase m U χ τ)
    (h : Compatible u d) (ha : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    (hν : Tendsto a (u:Filter I) atTop) (w : ∀ i, Counted U χ τ p (a i) (b i) (q i) (γ i)) :
    FiniteModel.action u (stage U Δ d) (atSquare χ γ)=1 := by
  have he : (fun i => (Δ i).π (atSquare χ γ i))=1 :=
    funext fun i => db.scalar_square (ha i) (γ i) (w i).sign
  rw [at_stage U Δ h,he,map_one,(db.prime_limit hν (fun i => (w i).toAuxiliary)).2,one_smul]
  exact map_one (RingHom.mapMatrix coeff)

variable [∀ i, Fintype (J i)] {C : ∀ i, (Δ i).π.ker → Geom m}
    {ξ : ArithmeticFiber n →+* R} {P : Matrix A N R}
    {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)} {o : Datum N R}

def Represents (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) (P : Matrix A N R) (o : Datum N R)
    (a : I → ℕ) (C : ∀ i, (Δ i).π.ker → Geom m) : Prop :=
  ∃ v : V R, ∀ x, evaluationRow f ξ P x *ᵥ o.y =
    chosen u Δ U a C d (ringHeight ξ) x +
      ((FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ) *ᵥ v - v)

omit [IsDomain R] [ValuationRing R] [DecidableEq N] in
theorem Represents.finite (hr : Represents f ξ P o a C) (db : RealBase m U χ τ)
    (h : Compatible u d) (ha : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    (hν : Tendsto a (u:Filter I) atTop) (w : ∀ i, Counted U χ τ p (a i) (b i) (q i) (γ i)) :
    evaluationRow f ξ P (atSquare χ γ) *ᵥ o.y =
      chosen u Δ U a C d (ringHeight ξ) (atSquare χ γ) := by
  obtain ⟨v,hv⟩ := hr
  rw [hv,finite_action db h ha hν w,←RingHom.mapMatrix_apply,map_one,one_mulVec,sub_self,
    add_zero]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.finite_action
#print axioms DotsCurve.Derivative.Distribution.Represents.finite