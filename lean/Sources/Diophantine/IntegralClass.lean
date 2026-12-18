import DotsNormalized

/-! CP268. Pass to limits before localizing. Actual finite-level
membership is only required modulo each open ideal. Neither the
old normalized cochain vector nor a representing coboundary is
needed as input after arithmetic specialization. -/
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

attribute [local instance] compact_sheet na_sheet


def Samples {H A : Type*} [Fintype A] (u : Ultrafilter I) (M : I → Matrix H A S)
    (q : I → A → S) (v : I → H → S) : Prop :=
  ∀ V : Ideal S, (V : Set S) ∈ 𝓝 (0:S) →
    ∀ᶠ i in (u:Filter I), ∀ r, Ideal.Quotient.mk V ((M i *ᵥ q i) r - v i r)=0

omit [IsDomain R] [ValuationRing R] in
theorem Samples.maps {H : Type*} {M : I → Matrix H A S} {v : I → H → S} {w : I → A → S}
    (he : Samples u M w v) (π : S →+* R) :
    (matrixAt u M).map π *ᵥ (fun j => π (atU u fun i => w i j)) =
      fun r => π (atU u fun i => v i r) := by
  let X : I → Matrix A Unit S := fun i => Matrix.of fun r _ => w i r
  let Y : I → Matrix H Unit S := fun i => Matrix.of fun r _ => v i r
  have hw : ModEqAt u (fun i => M i*X i) Y := by
    intro V hV
    filter_upwards [he V hV] with i hi
    apply Matrix.ext
    intro j r
    have hj := hi j
    rw [map_sub,sub_eq_zero] at hj
    exact hj
  have hx : matrixAt u M * matrixAt u X=matrixAt u Y :=
    hw.equal (tends_mul (matrixAt_tendsto u _) (matrixAt_tendsto u _))
      (matrixAt_tendsto u _)
  have hm : (matrixAt u M).map π * (matrixAt u X).map π =
      (matrixAt u Y).map π := by rw [←Matrix.map_mul,hx]
  funext j
  exact congrArg (fun Q => Q j ()) hm

structure IntegralClass (f : FiniteModel u (cutGroup χ) A B (stage U Δ d))
    (a : I → ℕ) (z : ∀ i, (Δ i).π.ker → Geom m)
    {H : Type*} (O : I → Matrix H A S) where
  w : I → A → S
  closed : Samples u O w (fun _ => 0)
  reads : ∀ x : I → cutGroup χ, Samples u (fun i => f.e i (x i)) w
    (fun i => (Δ i).raw U (a i) (z i) (d i) (x i))

theorem IntegralClass.realize {H : Type*} [Fintype H] {O : I → Matrix H A S}
    (e : IntegralClass f a z O)
    (c : Complement (globals₀ f ξ) L P W)
    (hc : ∀ i, Continuous (f.e i))
    (ht : globals₁ f ξ=T*C) (hC : C*globals₀ f ξ=0)
    {Y : Matrix N H R} (hy : C=Y*(matrixAt u O).map (ringHeight ξ))
    (hJ : Paired ε (C*P) D)
    (hn : Essential u Δ U a z d ξ) :
    ∃ o : Datum N R, o.M=C*P ∧ o.g=D *ᵥ o.y ∧
      CutEmbedding f ξ o P ∧ Represents f ξ P o a z := by
  let q : A → R := fun j => ringHeight ξ (atU u fun i => e.w i j)
  have hz : C *ᵥ q=0 := by
    unfold q
    rw [hy,←mulVec_mulVec,e.closed.maps (ringHeight ξ)]
    have ht : (fun j : H => ringHeight ξ (atU u fun _ => (0:H → S) j))=0 := by
      funext j
      change ringHeight ξ (atU u (fun _ : I => (0:S)))=0
      have hs : atU u (fun _ : I => (0:S))=0 :=
        tendsto_nhds_unique (toU u _) tendsto_const_nhds
      rw [hs,map_zero]
    rw [ht,mulVec_zero]
  have he (x : I → cutGroup χ) : (entries u f.e x).map (ringHeight ξ) *ᵥ q =
      chosen u Δ U a z d (ringHeight ξ) x :=
    (e.reads x).maps (ringHeight ξ)
  obtain ⟨o,hm,_,hg,ho,hr⟩ := c.realize hc ht hC hJ hz he hn
  exact ⟨o,hm,hg,ho,hr⟩

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.Samples.maps
#print axioms DotsCurve.Derivative.Distribution.IntegralClass.realize