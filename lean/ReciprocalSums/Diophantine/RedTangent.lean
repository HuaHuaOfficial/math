import ReciprocalSums.Diophantine.RedPoint

/-! Transfer actual duplication by a tangent. The denominator
is required to be a unit precisely on the nonvertical branch. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius WeierstrassCurve
open scoped Classical

variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {σ : Γ ℚ} {m : ℚ} {u : ZMod ℓ} [Fact ℓ.Prime]

theorem Red.tangent {x y : AA} {a b : ZMod ℓ}
    (hr : Red ρ (ι ℚ m) u) (hx : Red ρ x a) (hy : Red ρ y b)
    (hi : Red ρ (y- -y)⁻¹ (b- -b)⁻¹)
    (hn : y≠(E (ι ℚ m)).negY x y) (hm : b≠(E u).negY a b) :
    Red ρ ((E (ι ℚ m)).slope x x y y) ((E u).slope a a b b) := by
  rw [Affine.slope_of_Y_ne rfl hn,Affine.slope_of_Y_ne rfl hm,
    neg_y,neg_y,div_eq_mul_inv,div_eq_mul_inv]
  have h3 : Red ρ 3 (3:ZMod ℓ) := by simpa using Red.nat (ℓ:=ℓ) ρ 3
  have h2 : Red ρ 2 (2:ZMod ℓ) := by simpa using Red.nat (ℓ:=ℓ) ρ 2
  exact ((((h3.mul (hx.pow 2)).add ((h2.mul ((Red.one ρ).add hr).neg).mul hx)).add
    hr).sub ((Red.zero ρ).mul hy)).mul hi

theorem Red.tangent_x {x a' : AA} {a z : ZMod ℓ}
    (hr : Red ρ (ι ℚ m) u) (hx : Red ρ x a) (hs : Red ρ a' z) :
    Red ρ ((E (ι ℚ m)).addX x x a') ((E u).addX a a z) := by
  exact ((((hs.pow 2).add ((Red.zero ρ).mul hs)).sub ((Red.one ρ).add hr).neg).sub hx).sub hx

theorem Red.tangent_y {x y a' : AA} {a b z : ZMod ℓ}
    (hr : Red ρ (ι ℚ m) u) (hx : Red ρ x a) (hy : Red ρ y b) (hs : Red ρ a' z) :
    Red ρ ((E (ι ℚ m)).addY x x y a') ((E u).addY a a b z) := by
  rw [Affine.addY,Affine.addY,neg_y,neg_y]
  exact ((hs.mul ((hr.tangent_x hx hs).sub hx)).add hy).neg

theorem Carried.double {P : Geom m} {Q : Points u} (hc : Carried ρ P Q)
    (h : Residual ℓ σ ρ) (hr : Red ρ (ι ℚ m) u)
    (hf : act m σ P=P) (hb : pointBound P<ℓ) :
    Carried ρ (P+P) (Q+Q) := by
  cases hc with
  | zero => rw [add_zero,add_zero]; exact .zero
  | @some x y a b hp hq hx hy =>
    rw [act_some,Affine.Point.some.injEq] at hf
    have hi := (max_lt_iff.mp (max_lt_iff.mp hb).2).2
    by_cases hv : y=(E (ι ℚ m)).negY x y
    · have hv' : b=(E u).negY a b := by
        rw [neg_y] at hv ⊢
        exact hy.unique (show Red ρ y (-b) from hv.symm ▸ hy.neg)
      rw [Affine.Point.add_of_Y_eq rfl hv,Affine.Point.add_of_Y_eq rfl hv']
      exact .zero
    · have hny : y- -y≠0 := sub_ne_zero.mpr (by simpa only [neg_y] using hv)
      obtain ⟨hnb,hi'⟩ := h.inv (x:=y- -y) (by rw [map_sub,map_neg,hf.2])
        hi hny (hy.sub hy.neg)
      have hv' : b≠(E u).negY a b := by rw [neg_y];exact sub_ne_zero.mp hnb
      have hs := hr.tangent hx hy hi' hv hv'
      rw [Affine.Point.add_of_Y_ne hv,Affine.Point.add_of_Y_ne hv']
      exact .some (hr.tangent_x hx hs) (hr.tangent_y hx hy hs)

end ReciprocalSums.EllipticCurves.TateImage
