import ReciprocalSums.TraceDivisibility.Good

/-! A point of the companion whose 2-power multiple is rational
is already rational. The good-prime valuation at the *same* p
is essential to the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

lemma extend_inj (χ : Quad ℚ) (m : ℚ) : Function.Injective (extend χ m) :=
  onPoints_injective (algebraMap ℚ (cutField χ)) rfl

lemma over_inj (χ : Quad ℚ) (m : ℚ) : Function.Injective (overCut χ m) :=
  onPoints_injective (cutField χ).val.toRingHom rfl

lemma over_extend (χ : Quad ℚ) (P : Points m) : overCut χ m (extend χ m P) = base m P := by
  cases P <;> rfl

lemma rational_two (s : Sample K ε m) (χ : Quad ℚ)
    {P : Points (fieldParam χ m)} (ht : (2:ℕ) • P=0) :
    P ∈ (extend χ m).range := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    rw [two_smul] at ht
    have he := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := by linear_combination he.2/2
    have hx : x=0 ∨ x=1 ∨ x=fieldParam χ m := by
      simpa [hy,mul_eq_zero,sub_eq_zero,or_assoc] using (equation.mp h.1).symm
    have hv (z : ℚ) (hz : (0:ℚ)^2=z*(z-1)*(z-m)) (h₀ : fieldParam χ z=x) :
        Affine.Point.some x y h ∈ (extend χ m).range := by
      let he := (smooth s.gates.1.ne' s.gates.2.1.ne).mpr hz
      refine ⟨Affine.Point.some z 0 he,?_⟩
      change onPoints (algebraMap ℚ (cutField χ)) rfl (Affine.Point.some z 0 he) = _
      rw [onPoints,Affine.Point.some.injEq]
      exact ⟨h₀,(map_zero _).trans hy.symm⟩
    rcases hx with hx|hx|hx
    · exact hv 0 (by ring) ((map_zero _).trans hx.symm)
    · exact hv 1 (by ring) ((map_one _).trans hx.symm)
    · exact hv m (by ring) hx.symm

lemma rational_half (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (P : Points (fieldParam χ m))
    (hp : (2:ℕ) • P ∈ (extend χ m).range) : P ∈ (extend χ m).range := by
  obtain ⟨Q,hQ⟩ := hp
  have hq : Q ∈ doubled m := (reflect_doubled s h hd Q).mp ⟨P,hQ.symm⟩
  obtain ⟨U,hU⟩ := hq
  change (2:ℕ) • U=Q at hU
  have hT : (2:ℕ) • (P-extend χ m U)=0 := by
    rw [smul_sub,←map_nsmul,hU,hQ,sub_self]
  have hm := (extend χ m).range.add_mem (rational_two s χ hT)
    (show extend χ m U ∈ (extend χ m).range from ⟨U,rfl⟩)
  rwa [sub_add_cancel] at hm

lemma rational_root (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (P : Points (fieldParam χ m)) (n : ℕ)
    (hp : (2:ℕ)^n • P ∈ (extend χ m).range) : P ∈ (extend χ m).range := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ',mul_smul] at hp
    exact ih (rational_half s h hd _ hp)

end ReciprocalSums.TraceDivisibility
