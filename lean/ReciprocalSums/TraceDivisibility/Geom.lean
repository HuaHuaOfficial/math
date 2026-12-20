import ReciprocalSums.TraceDivisibility.Descend

/-! A single fixed point of the companion over the algebraic closure
need only be nonvertical. Its dyadic divisibility is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

open WeierstrassCurve

def Alive (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ P : Geom m, P ∈ overQuadratic m χ ∧ (2:ℕ) • P≠0

def Ordinate (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ x y : cutField χ, y≠0 ∧ y^2=x*(x-1)*(x-fieldParam χ m)

lemma nonvertical {k : Type*} [Field k] [CharZero k] [DecidableEq k]
    {m x y : k} (h : (E m).Nonsingular x y) :
    (2:ℕ) • (Affine.Point.some x y h : Points m)≠0 ↔ y≠0 := by
  rw [two_nsmul]
  constructor
  · intro hh hy
    exact hh (Affine.Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero]))
  intro hy hh
  have he := eq_neg_of_add_eq_zero_left hh
  rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
  exact hy (by linear_combination he.2/2)

theorem ordinate_iff (s : Sample K ε m) (χ : Quad ℚ) :
    Ordinate m χ ↔ Alive m χ := by
  have hn : fieldParam χ m≠0 :=
    fun h => s.gates.1.ne' ((algebraMap ℚ (cutField χ)).injective (h.trans (map_zero _).symm))
  have hl : fieldParam χ m≠1 :=
    fun h => s.gates.2.1.ne ((algebraMap ℚ (cutField χ)).injective (h.trans (map_one _).symm))
  constructor
  · rintro ⟨x,y,hy,hxy⟩
    let P : Points (fieldParam χ m) := .some _ _ ((smooth hn hl).mpr hxy)
    refine ⟨overCut χ m P,(cut_points χ m _).mpr ⟨P,rfl⟩,?_⟩
    rw [←map_nsmul]
    intro hh
    exact (nonvertical ((smooth hn hl).mpr hxy)).mpr hy
      (over_inj χ m (hh.trans (map_zero _).symm))
  rintro ⟨Q,hQ,hq⟩
  obtain ⟨P,rfl⟩ := (cut_points χ m Q).mp hQ
  have hnz : (2:ℕ) • P≠0 := fun hz => hq (by rw [←map_nsmul,hz,map_zero])
  cases P with
  | zero => exact (hnz (smul_zero _)).elim
  | some x y hxy => exact ⟨x,y,(nonvertical hxy).mp hnz,equation.mp hxy.1⟩

theorem alive_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Alive m χ ↔ RankHere m := by
  constructor
  · rintro ⟨P,hP',h₂⟩
    obtain ⟨T,rfl⟩ := (geometric_equality s h hd P).mp hP'
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,he,-⟩ := s.gates
    unfold RankHere
    rw [he.mpr ⟨T,?_⟩]
    · exact Nat.zero_lt_one
    intro htor
    have ht : IsOfFinAddOrder (extend χ m T) := by
      obtain ⟨n,hn,ht⟩ := htor.exists_nsmul_eq_zero
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [←map_nsmul,ht,map_zero]⟩
    exact h₂ (by rw [←over_extend χ,←map_nsmul,cut_torsion s h hd ht,map_zero])
  intro hr
  obtain ⟨x,y,hx,h₁,hy,hs⟩ := ReciprocalSums.Diophantine.Trace.sample_rational s hr
  have hny : y≠0 := by
    have hx' : x≠m := fun hxm => s.gates.2.2.2.1 (hxm ▸ hs)
    intro hu
    exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr h₁.ne)) (sub_ne_zero.mpr hx')
      (by rw [←hy,hu];norm_num)
  apply (ordinate_iff s χ).mp
  let j := algebraMap ℚ (cutField χ)
  exact ⟨j x,j y,fun he => hny (j.injective (he.trans (map_zero j).symm)),
    by simpa only [map_pow,map_sub,map_mul,map_one] using congrArg j hy⟩

end ReciprocalSums.TraceDivisibility
