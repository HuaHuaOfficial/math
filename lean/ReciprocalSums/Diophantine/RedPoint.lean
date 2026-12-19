import ReciprocalSums.Diophantine.RedModel

/-! A fixed geometric point specializes to an actual point
on the reduced model over F_ℓ. Infinity stays infinity. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius WeierstrassCurve
open scoped Classical

variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {σ : Γ ℚ} {m : ℚ} {u : ZMod ℓ} [Fact ℓ.Prime]

def pointBound : Geom m → ℕ
  | .zero => 0
  | .some x y _ => max (denBound x) (max (denBound y) (denBound (y- -y)⁻¹))

inductive Carried (ρ : ZI →+* k) : Geom m → Points u → Prop
  | zero : Carried ρ 0 0
  | some {x y : AA} {a b : ZMod ℓ} {hp : (E (ι ℚ m)).Nonsingular x y}
      {hq : (E u).Nonsingular a b} (hx : Red ρ x a) (hy : Red ρ y b) :
      Carried ρ (.some x y hp) (.some a b hq)

theorem Carried.zero_iff {P : Geom m} {Q : Points u} (h : Carried ρ P Q) :
    P=0 ↔ Q=0 := by
  cases h with
  | zero => exact iff_of_true rfl rfl
  | @some _ _ _ _ hp hq _ _ =>
    exact iff_of_false (Affine.Point.some_ne_zero hp) (Affine.Point.some_ne_zero hq)

theorem Residual.carry (h : Residual ℓ σ ρ)
    (hr : Red ρ (ι ℚ m) u) (hd : (E u).Δ≠0)
    {P : Geom m} (hf : act m σ P=P) (hb : pointBound P<ℓ) :
    ∃ Q : Points u, Carried ρ P Q := by
  cases P with
  | zero => exact ⟨0,.zero⟩
  | some x y hp =>
    rw [act_some,Affine.Point.some.injEq] at hf
    obtain ⟨hbx,hby⟩ := max_lt_iff.mp hb
    obtain ⟨a,ha⟩ := h.specialize hf.1 hbx
    obtain ⟨b,hb'⟩ := h.specialize hf.2 (max_lt_iff.mp hby).1
    have he := equation.mp hp.1
    have hc := hb'.pow 2
    rw [he] at hc
    have hq : (E u).Nonsingular a b := by
      rw [←Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation]
      exact hc.unique ((ha.mul (ha.sub (Red.one ρ))).mul (ha.sub hr))
    exact ⟨.some a b hq,.some ha hb'⟩

end ReciprocalSums.EllipticCurves.TateImage
