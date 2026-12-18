import DotsRectangle

noncomputable section
namespace DotsDegreeOne
open DotsRectangle

/-- An old coefficient and two rational primes cannot fall in a genuinely
degree-two residue relation at a new prime unless the two quotients collide. -/
theorem forced_linear_collision {p C X Y : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E] {θ : E}
    (hθ : θ ∉ Set.range (algebraMap (ZMod p) E))
    (hC : ¬ p∣C) (hX : X.Prime) (hY : Y.Prime)
    (h : algebraMap (ZMod p) E (↑(C*X) : ZMod p) =
      θ * algebraMap (ZMod p) E (Y:ZMod p)) :
    X=Y := by
  have hy : (Y:ZMod p)=0 := by
    by_contra hyn
    apply hθ
    refine ⟨((C*X:ℕ):ZMod p)/(Y:ZMod p),?_⟩
    rw [map_div₀]
    have hf := (algebraMap (ZMod p) E).injective
    have hden : algebraMap (ZMod p) E (Y:ZMod p) ≠ 0 :=
      fun he => hyn (hf (by simpa using he))
    exact (div_eq_iff hden).2 h
  have hx : ((C*X:ℕ):ZMod p)=0 := by
    apply (algebraMap (ZMod p) E).injective
    simpa [hy] using h
  have hp : p.Prime := Fact.out
  have hx' : p∣X := (hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff (C*X) p).mp hx)).resolve_left hC
  have hy' : p∣Y := (ZMod.natCast_eq_zero_iff Y p).mp hy
  exact (((Nat.dvd_prime hX).mp hx').resolve_left hp.ne_one).symm.trans
    (((Nat.dvd_prime hY).mp hy').resolve_left hp.ne_one)

/-- Shrink the original open real chart away from its single equality line.
No point count, additional asymptotic, or partition of the parameter range. -/
theorem avoidWithin (A : ℕ) {t η : ℚ} (hη : 0<η) :
    ∃ t' η' : ℚ, 0<η' ∧ ∀ x y : ℝ, Inside t' η' x y →
      Inside t η x y ∧ x ≠ (A:ℝ)*y := by
  let a : ℚ := A
  let u : ℚ := if t=a then t+η/2 else t
  have hua : u≠a := by
    by_cases ht : t=a
    · simp [u,ht,ne_of_gt (half_pos hη)]
    · simp [u,ht]
  have hut : |u-t| ≤ η/2 := by
    by_cases ht : t=a
    · have h : u-t=η/2 := by simp [u,ht]
      rw [h,abs_of_nonneg ((half_pos hη).le)]
    · simp [u,ht,(half_pos hη).le]
  let ρ := min (η/2) (|u-a|/(2*(a+1)))
  have hap : 0<a+1 := by dsimp [a]; positivity
  have hρ : 0<ρ := lt_min (half_pos hη)
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hua)) (by positivity))
  have hρ₁ : ρ≤η/2 := min_le_left _ _
  have hρ₂ : ρ≤|u-a|/(2*(a+1)) := min_le_right _ _
  refine ⟨u,ρ,hρ,?_⟩
  intro x y h
  have hv₁ : (ρ:ℝ) ≤ (η:ℝ)/2 := by exact_mod_cast hρ₁
  have hv₂' : (ρ:ℝ) ≤ |(u:ℝ)-(a:ℝ)|/(2*((a:ℝ)+1)) := by
    exact_mod_cast hρ₂
  have hv₂ : (ρ:ℝ) ≤ |(u:ℝ)-(A:ℝ)|/(2*((A:ℝ)+1)) := by simpa [a] using hv₂'
  have hcenter : |(u:ℝ)-(t:ℝ)| ≤ (η:ℝ)/2 := by exact_mod_cast hut
  have hnon : |(u:ℝ)-(A:ℝ)| ≠ 0 := by
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hua))
  constructor
  · have hyη : 0 ≤ (η:ℝ) := by exact_mod_cast hη.le
    refine ⟨?_,h.2.trans (by linarith)⟩
    calc
      |x-(t:ℝ)| = |(x-(u:ℝ))+((u:ℝ)-(t:ℝ))| := by ring_nf
      _ ≤ |x-(u:ℝ)|+|(u:ℝ)-(t:ℝ)| := abs_add_le _ _
      _ ≤ _ := by linarith [h.1]
  · intro he
    have hs : (u:ℝ)-(A:ℝ) = ((u:ℝ)-x)+(A:ℝ)*(y-1) := by rw [he]; ring
    have hc : |(u:ℝ)-(A:ℝ)| ≤ ((A:ℝ)+1)*(ρ:ℝ) := by
      calc
       _ ≤ |(u:ℝ)-x| + |(A:ℝ)*(y-1)| := hs ▸ abs_add_le _ _
       _ = |x-(u:ℝ)|+(A:ℝ)*|y-1| := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(A:ℝ)),abs_sub_comm (u:ℝ) x]
       _ ≤ _ := by
         have ha := mul_le_mul_of_nonneg_left h.2 (by positivity : 0≤(A:ℝ))
         nlinarith [h.1]
    have hpos : 0<2*((A:ℝ)+1) := by positivity
    have hd := (le_div_iff₀ hpos).mp hv₂
    have hh : 0≤|(u:ℝ)-(A:ℝ)| := abs_nonneg _
    have hzero : |(u:ℝ)-(A:ℝ)|=0 := by nlinarith
    exact hnon hzero

theorem strictAvoid (A : ℕ) {K : ℕ} {t η : ℚ} (h : Strict K t η) :
    ∃ t' η' : ℚ, Strict K t' η' ∧ ∀ x y : ℝ, Inside t' η' x y →
       Inside t η x y ∧ x≠(A:ℝ)*y := by
  obtain ⟨t',η',hη',havoid⟩ := avoidWithin A h.1
  exact ⟨t',η',⟨hη',fun x y hx => h.2 x y (havoid x y hx).1⟩,havoid⟩

#print axioms forced_linear_collision
#print axioms avoidWithin
#print axioms strictAvoid

/-- Uses the actual x,y chart and an abstract residue field map. An ideal
assembly can apply this after identifying a degree-two residue as generated
by theta. -/
theorem centered_chart_residue_base {p A x X Y : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E] {θ : E}
    {t η : ℚ} {H : ℝ}
    (havoid : ∀ u v : ℝ, Inside t η u v → u≠(A:ℝ)*v)
    (hxy : Inside t η ((x:ℝ)/H) ((Y:ℝ)/H))
    (hx : x=A*X) (hA : ¬p∣A)
    (hX : X.Prime) (hY : Y.Prime)
    (h : algebraMap (ZMod p) E (x:ZMod p) = θ * algebraMap (ZMod p) E (Y:ZMod p)) :
    θ ∈ Set.range (algebraMap (ZMod p) E) := by
  by_contra hh
  have h' : algebraMap (ZMod p) E ((A*X:ℕ):ZMod p) = θ * algebraMap (ZMod p) E (Y:ZMod p) := by
    simpa only [hx] using h
  have heq := forced_linear_collision hh hA hX hY h'
  apply havoid _ _ hxy
  rw [hx,heq]
  push_cast
  ring

#print axioms centered_chart_residue_base
end DotsDegreeOne
