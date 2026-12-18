import DotsGlobalSplit

/-! CP267a. Split off degree zero in a finite cochain chart. The
complement is constructed over the local ring itself, before
reducing the complex. No PID or dimension hypothesis is used. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Matrix
open scoped Classical

variable {R A T : Type*} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    [CommRing R] [IsLocalRing R]

structure Complement {N : Type*} [Fintype N] [DecidableEq N]
    (D : Matrix A T R) (L : Matrix T A R) (P : Matrix A N R) (W : Matrix N A R) : Prop where
  split : L*D=1
  annihilate : L*P=0
  retract : W*P=1
  project : P*W=1-D*L

theorem complement_exists {D : Matrix A T R} {L : Matrix T A R} (he : L*D=1) :
    ∃ (n : ℕ) (P : Matrix A (Fin n) R) (W : Matrix (Fin n) A R), Complement D L P W := by
  let l := Matrix.toLin' L
  let m := Matrix.toLin' (1-D*L)
  have hm (x) : l (m x)=0 := by
    rw [show m x=(1-D*L) *ᵥ x from rfl,show l=Matrix.toLin' L from rfl,
      Matrix.toLin'_apply,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,
      ←Matrix.mul_assoc,he,Matrix.one_mul,sub_self,Matrix.zero_mulVec]
  let r := m.codRestrict (LinearMap.ker l) hm
  have hr (x : LinearMap.ker l) : r x=x := by
    apply Subtype.ext
    change (1-D*L) *ᵥ (x:A → R)=x.val
    have hx : L *ᵥ x.val=0 := x.property
    rw [sub_mulVec,one_mulVec,←mulVec_mulVec,hx,mulVec_zero,sub_zero]
  have := Module.Finite.of_surjective r (fun x => ⟨x.val,hr x⟩)
  have := Module.Flat.of_retract (LinearMap.ker l).subtype r
    (LinearMap.ext fun x => hr x)
  have : Module.Free R (LinearMap.ker l) := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R (LinearMap.ker l)).equivFun
  let p := (LinearMap.ker l).subtype.comp e.symm.toLinearMap
  let w := e.toLinearMap.comp r
  refine ⟨_,LinearMap.toMatrix' p,LinearMap.toMatrix' w,he,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',map_zero]
    exact LinearMap.ext fun x => (e.symm x).property
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    change e (r (e.symm x).val)=x
    rw [hr,LinearEquiv.apply_symm_apply]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change (e.symm (e (r x))).val=m x
    rw [LinearEquiv.symm_apply_apply]
    rfl

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.complement_exists
/-! CP267b. An actual normalized chart at an arithmetic localization.
The map to unrestricted global cohomology is injective on all
homogeneous cut solutions, including non-lifting residual solutions.
Only the global chain factorization and the split chart are used. -/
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


variable {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}
    {ξ : ArithmeticFiber n →+* R} {L : Matrix (Fin 2) A R}
    {P : Matrix A N R} {W C : Matrix N A R} {o : Datum N R}
    {T : Matrix B N R}


def globals₀ (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) :=
  (matrixAt u f.d₀).map (ringHeight ξ)

def globals₁ (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (ξ : ArithmeticFiber n →+* R) :=
  (matrixAt u f.d₁).map (ringHeight ξ)

omit [IsDomain R] [ValuationRing R] in
theorem normalize (base : Base m U χ τ) (h : Compatible u d)
    (f : FiniteModel u (cutGroup χ) A B (stage U Δ d)) (ξ : ArithmeticFiber n →+* R)
    [IsLocalRing R] :
    ∃ (k : ℕ) (L : Matrix (Fin 2) A R) (P : Matrix A (Fin k) R)
      (W : Matrix (Fin k) A R), Complement (globals₀ f ξ) L P W := by
  obtain ⟨L,hL⟩ := height_split base h f ξ
  obtain ⟨k,P,W,hw⟩ := complement_exists hL
  exact ⟨k,L,P,W,hw⟩

theorem Complement.embedding (c : Complement (globals₀ f ξ) L P W)
    (hc : ∀ i, Continuous (f.e i))
    (ht : globals₁ f ξ=T*C) (ho : o.M=C*P) : CutEmbedding f ξ o P := by
  let π := residue R
  refine ⟨hc,?_,?_⟩
  · intro w
    have hv : (o.M.map π) *ᵥ w.val=0 := w.property
    have hD : globals₁ f ξ * P=T*o.M := by rw [ht,ho,Matrix.mul_assoc]
    change (globals₁ f ξ).map π *ᵥ (P.map π *ᵥ w.val)=0
    rw [mulVec_mulVec,←Matrix.map_mul,hD,Matrix.map_mul,←mulVec_mulVec,hv,mulVec_zero]
  · intro w v hv
    change (globals₀ f ξ).map π *ᵥ v=P.map π *ᵥ w.val at hv
    have hv' := congrArg (fun r => L.map π *ᵥ r) hv
    rw [mulVec_mulVec,mulVec_mulVec,←Matrix.map_mul,←Matrix.map_mul,c.split,
      c.annihilate] at hv'
    have hz : v=0 := by simpa using hv'
    rw [hz,mulVec_zero] at hv
    have hw := congrArg (fun r => W.map π *ᵥ r) hv
    rw [mulVec_zero,mulVec_mulVec,←Matrix.map_mul,c.retract] at hw
    exact Subtype.ext (by simpa using hw.symm)

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.normalize
#print axioms DotsCurve.Derivative.Distribution.Complement.embedding
/-! CP267c. The normalized Selmer vector comes from the actual
cochain, not an independently specified element in the kernel.
Nonzero modulo global coboundaries is needed only before charting. -/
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


variable {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}
    {ξ : ArithmeticFiber n →+* R} {L : Matrix (Fin 2) A R}
    {P : Matrix A N R} {W C : Matrix N A R} {o : Datum N R}
    {T : Matrix B N R}

variable [∀ i, Fintype (J i)] {a : I → ℕ} {z : ∀ i, (Δ i).π.ker → Geom m}
    {q : A → R} {ε : R} {D : Matrix N N R}

def Essential (u : Ultrafilter I) (Δ : ∀ i, Distribution χ (J i))
    (U : Axes (Geom m)) (a : I → ℕ) (z : ∀ i, (Δ i).π.ker → Geom m)
    (d : ∀ i, J i → S) (ξ : ArithmeticFiber n →+* R) : Prop :=
  ¬∃ v : V R, ∀ x, chosen u Δ U a z d (ringHeight ξ) x =
    (FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ) *ᵥ v - v

omit [IsDomain R] [ValuationRing R] in
theorem Complement.reading (c : Complement (globals₀ f ξ) L P W)
    (hr : ∀ x, (entries u f.e x).map (ringHeight ξ) *ᵥ q =
      chosen u Δ U a z d (ringHeight ξ) x) (x : I → cutGroup χ) :
    evaluationRow f ξ P x *ᵥ (W *ᵥ q) = chosen u Δ U a z d (ringHeight ξ) x +
      ((FiniteModel.action u (stage U Δ d) x).map (ringHeight ξ) *ᵥ (-(L *ᵥ q)) - (-(L *ᵥ q))) := by
  let π := ringHeight ξ
  have hD : (entries u f.e x).map π * globals₀ f ξ =
      (FiniteModel.action u (stage U Δ d) x).map π - 1 := by
    rw [globals₀,←Matrix.map_mul,f.zero,Matrix.map_sub π (map_sub π)]
    simp
  rw [evaluationRow,←mulVec_mulVec,show P *ᵥ (W *ᵥ q)=(P*W) *ᵥ q from mulVec_mulVec ..,c.project,sub_mulVec,one_mulVec,
    ←mulVec_mulVec,mulVec_sub,hr,mulVec_mulVec,hD,sub_mulVec,one_mulVec,mulVec_neg]
  dsimp only [π]
  abel

theorem Complement.realize (c : Complement (globals₀ f ξ) L P W)
    (hc : ∀ i, Continuous (f.e i))
    (ht : globals₁ f ξ=T*C) (hC : C*globals₀ f ξ=0)
    (hJ : Paired ε (C*P) D)
    (hclosed : C *ᵥ q=0)
    (hr : ∀ x, (entries u f.e x).map (ringHeight ξ) *ᵥ q =
      chosen u Δ U a z d (ringHeight ξ) x)
    (hn : Essential u Δ U a z d ξ) :
    ∃ o : Datum N R, o.M=C*P ∧ o.y=W *ᵥ q ∧ o.g=D *ᵥ o.y ∧
      CutEmbedding f ξ o P ∧ Represents f ξ P o a z := by
  have hz : (C * P) *ᵥ (W *ᵥ q)=0 := by
    rw [←mulVec_mulVec,show P *ᵥ (W *ᵥ q)=(P*W) *ᵥ q from mulVec_mulVec ..,c.project,sub_mulVec,one_mulVec,←mulVec_mulVec,
      mulVec_sub,hclosed,mulVec_mulVec,hC,zero_mulVec,sub_zero]
  have hne : W *ᵥ q≠0 := by
    intro hq
    apply hn
    refine ⟨L *ᵥ q,fun x => ?_⟩
    have he := c.reading hr x
    rw [hq,mulVec_zero,mulVec_neg] at he
    rw [show chosen u Δ U a z d (ringHeight ξ) x = _ from
      (eq_neg_of_add_eq_zero_left he.symm)]
    abel
  let o : Datum N R := ⟨_,_,D *ᵥ (W *ᵥ q),hz,hJ.left hz,hne⟩
  exact ⟨o,rfl,rfl,rfl,c.embedding hc ht rfl,-(L *ᵥ q),c.reading hr⟩

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.Complement.reading
#print axioms DotsCurve.Derivative.Distribution.Complement.realize