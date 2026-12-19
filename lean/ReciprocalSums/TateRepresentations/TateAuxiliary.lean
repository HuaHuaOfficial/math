import ReciprocalSums.TateRepresentations.TateFiniteTest
import ReciprocalSums.TateRepresentations.TateOdd
import ReciprocalSums.TateRepresentations.TateInert

/-! Actual auxiliary Frobenius with simultaneously prescribed
square test on the quadratic group, arbitrary dyadic precision and
an arbitrarily large exclusion bound. 'trace' here is the Tate
trace; no modularity or good-reduction comparison is presumed. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.Frobenius ReciprocalSums.TateModule Filter
open scoped Classical Topology
variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {η : cutGroup χ} {p : ℕ}

structure Auxiliary (U : Axes (Geom m)) (χ : Quad ℚ) (τ : Γ ℚ)
    (p n L ℓ : ℕ) (g : Γ ℚ) : Prop where
  prime : ℓ.Prime
  fresh : L<ℓ
  past : p<ℓ
  odd : 2<ℓ
  frob : AbsoluteFrob ℓ g
  sign : χ g = -1
  inert : ¬IsSquare (-(p:ZMod ℓ))
  minus : 2^(n+1) ∣ ℓ+1
  close : digitMat n (action U g) = digitMat n (action U τ)
  trace : ReciprocalSums.TateModule.digits n (action U g).trace=0
  square : digitMat n (action U (g^2))=1

theorem RealBase.auxiliary (d : RealBase m U χ τ) (hp : 0<p)
    (hχ : Cuts (-(p:ℚ)) χ) (hη : overCut U χ η=1) (hc : cyclo η.val=1)
    (n L : ℕ) {Q : cutGroup χ → Prop} (hQ : ∀ᶠ x in 𝓝 1, Q x) :
    ∃ (ℓ : ℕ) (g : Γ ℚ) (j : ℕ), Auxiliary U χ τ p n L ℓ g ∧
      Q (((reflect χ τ η*η)^(2*j+1))⁻¹*squareAt χ g) := by
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Ω ℚ) (by positivity : 0<2^n)
  have hP := ((open_cut χ).and (finite_action U n)).and (open_fixed ζ)
  obtain ⟨ℓ,hℓ,hL,g,j,hg,⟨⟨h₁,h₂⟩,h₃⟩,he⟩ :=
    with_square (τ*η.val) (max 2 (max p L)) hP (cut_test hQ)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hl : 2<ℓ := by omega
  have hb : p<ℓ := by omega
  let a := (τ*η.val)^(2*j+1)
  have hs : χ g= -1 := by
    calc
      _ = χ (a*(a⁻¹*g)) := by rw [mul_inv_cancel_left]
      _ = -1 := by rw [map_mul,h₁,mul_one]; exact odd_cut d.toBase η j
  have hm : digitMat n (action U g) = digitMat n (action U τ) := by
    calc
      _ = digitMat n (action U (a*(a⁻¹*g))) := by rw [mul_inv_cancel_left]
      _ = _ := by
        rw [map_mul,map_mul,h₂,mul_one]
        exact congrArg (digitMat n) (odd_action d.toBase hη j)
  refine ⟨ℓ,g,j,⟨hℓ,by omega,hb,hl,hg,hs,inert_residue hp hl hb hχ hg hs,?_,hm,?_,?_⟩,?_⟩
  · apply frob_dyadic hl hg hζ
    calc
      _ = (a*(a⁻¹*g)) ζ * ζ := by rw [mul_inv_cancel_left]
      _ = 1 := by rw [AlgEquiv.mul_apply,h₃]; exact odd_cyclo d.real hc hζ j
  · have ht : ReciprocalSums.TateModule.digits n (action U g).trace =
        ReciprocalSums.TateModule.digits n (action U τ).trace := by
      rw [Matrix.trace_fin_two,Matrix.trace_fin_two,map_add,map_add]
      exact congrArg₂ (·+·) (congrArg (fun A => A 0 0) hm) (congrArg (fun A => A 1 1) hm)
    rw [ht,d.trace,map_zero]
  · rw [map_pow,map_pow,hm,←map_pow,←map_pow,d.order,map_one,map_one]
  · rw [←square_ident d.order η]
    exact he _ rfl

end ReciprocalSums.EllipticCurves.TateImage
