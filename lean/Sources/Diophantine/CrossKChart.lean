import DotsCrossKCurve
import DotsCrossChart

/-! Literal split coverings and the two translation characters.
    At the roots the zero coordinate is replaced by the corresponding
    derivative, so this equivalence includes all 2-torsion and infinity. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open WeierstrassCurve
open DotsCurve (adjusted)
open AstraSelmer (radial radial_same radial_flip sign sign_one sign_neg_one)
variable {k : Type} [Field k] [DecidableEq k] {α β a b : k}

theorem reading (P : Points α β) (ha : α ≠ 0) :
    RawReading α β (pair P).1 (pair P).2 := by
  cases P with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | some x y h =>
    by_cases h0 : x = 0
    · subst x
      exact .inr (.inl (by simp [pair, adjusted,ha]))
    by_cases h1 : x = α
    · subst x
      exact .inr (.inr (.inl (by simp [pair,adjusted,ha])))
    have hd := sub_ne_zero.mpr h1
    simp only [pair_some,adjusted,if_neg h0,if_neg hd]
    exact .inr (.inr (.inr (.inr ⟨h0,hd,rfl,y,equation.mp h.1⟩)))

variable [CharZero k] (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

include ha hb hab in
theorem of_reading {z d : k} (h : RawReading α β z d) :
    ∃ P : Points α β, pair P = (z,d) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hz,hd,rfl,y,hy⟩
  · exact ⟨0,rfl⟩
  · exact ⟨T₀ ha hb hab,by simp [T₀,pair,adjusted,ha]⟩
  · exact ⟨Ta ha hb hab,by simp [Ta,pair,adjusted,ha]⟩
  · exact ⟨Tb ha hb hab,by simp [Tb,pair,adjusted,hb,neg_sub,sub_ne_zero.mpr hab.symm]⟩
  · exact ⟨.some z y ((smooth ha hb hab).mpr hy),by simp only [pair_some,adjusted,
       if_neg hz,if_neg hd]⟩

include ha hb hab in
theorem point_iff (hx : a ≠ 0) (hy : b ≠ 0) :
    SplitChart α β a b ↔ ∃ P : Points α β, Represents P a b := by
  rw [SplitChart.iff_reading hx hy ha hb hab]
  constructor
  · rintro ⟨z,d,hr,hz,hd⟩
    obtain ⟨P,hP⟩ := of_reading ha hb hab hr
    exact ⟨P,by rw [Represents,hP]; exact ⟨hz,hd⟩⟩
  rintro ⟨P,hP⟩
  exact ⟨_,_,reading P ha,hP⟩

theorem translate_zero (R : Points α β) (hn : R+R ≠ 0) :
    roots (R+T₀ ha hb hab) = ((roots R).1,-(roots R).2) := by
  cases R with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := equation.mp h.1
    have hx : x≠0 := fun e => pow_ne_zero 2 hy (by rw [he,e];ring)
    have hX : (E α β).addX x 0 ((E α β).slope x 0 y 0) = α*β/x := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,E,zero_mul,sub_zero,add_zero]
      field_simp
      linear_combination he
    have hY : (E α β).addY x 0 y ((E α β).slope x 0 y 0) = -(α*β)*y/x^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [T₀,Affine.Point.add_of_X_ne hx,roots_some,roots_some,hX,hY]
    refine Prod.ext (radial_same (mul_ne_zero ha hb) hx hy) ?_
    change radial (α*(α-β)) (α*β/x-α) (-(α*β)*y/x^2) =
      -radial (α*(α-β)) (x-α) y
    have hd : α*(α-β)-(-α)^2 = -(α*β) := by ring
    have h1 : α*(α-β)-(-α)^2 ≠ 0 := hd.trans_ne (neg_ne_zero.mpr (mul_ne_zero ha hb))
    have h2 : x-α-(-α) ≠ 0 := by simpa using hx
    have ht := radial_flip h1 h2 hy
    rw [show x-α-(-α) = x by ring,hd,
      show ((-α)*(x-α)-α*(α-β))/x = α*β/x-α by field_simp;ring] at ht
    exact ht

theorem translate_a (R : Points α β) (hn : R+R ≠ 0) :
    roots (R+Ta ha hb hab) = (-(roots R).1,(roots R).2) := by
  cases R with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := equation.mp h.1
    have hx : x≠α := fun e => pow_ne_zero 2 hy (by rw [he,e];ring)
    have hx' := sub_ne_zero.mpr hx
    have hX : (E α β).addX x α ((E α β).slope x α y 0) = α*(x-β)/(x-α) := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,E,zero_mul,sub_zero,add_zero]
      field_simp
      linear_combination he
    have hY : (E α β).addY x α y ((E α β).slope x α y 0) = -(α*(α-β))*y/(x-α)^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [Ta,Affine.Point.add_of_X_ne hx,roots_some,roots_some,hX,hY]
    apply Prod.ext
    · change radial (α*β) (α*(x-β)/(x-α)) (-(α*(α-β))*y/(x-α)^2) = -radial (α*β) x y
      have hd : α*β-α^2 = -(α*(α-β)) := by ring
      have h1 : α*β-α^2 ≠ 0 := hd.trans_ne (neg_ne_zero.mpr (mul_ne_zero ha (sub_ne_zero.mpr hab)))
      have ht := radial_flip h1 hx' hy
      rw [hd,show α*x-α*β = α*(x-β) by ring] at ht
      exact ht
    · change radial (α*(α-β)) (α*(x-β)/(x-α)-α) (-(α*(α-β))*y/(x-α)^2) =
        radial (α*(α-β)) (x-α) y
      rw [show α*(x-β)/(x-α)-α = (α*(α-β))/(x-α) by field_simp;ring]
      exact radial_same (mul_ne_zero ha (sub_ne_zero.mpr hab)) hx' hy

theorem translate_torsion (R : Points α β) (hn : R+R ≠ 0) (u v : ℤˣ) :
    roots (R+torsion ha hb hab u v) =
      (sign k u * (roots R).1,sign k v * (roots R).2) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · simp
  · simp [translate_zero ha hb hab R hn]
  · simp [translate_a ha hb hab R hn]
  · have ht : R+Ta ha hb hab+(R+Ta ha hb hab) ≠ 0 := by
      rw [add_add_add_comm,t1_double,add_zero]
      exact hn
    rw [tornn,←t10,←add_assoc,translate_zero ha hb hab _ ht,translate_a ha hb hab _ hn]
    simp

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.reading
#print axioms DotsLift.CrossPrime.Triad.point_iff
#print axioms DotsLift.CrossPrime.Triad.translate_torsion
