import ReciprocalSums.LevelStructures.CrossKCarry

/-! All three finite two-torsion branches specialize bijectively;
addition at equal reductions is recovered by translation and halving. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open ReciprocalSums.EllipticCurves.Good (store inc drop Sp primitive affine_eq lift_entry normalize spec)
open scoped Classical WeierstrassCurve.Projective
variable {k : Type} [Field k] {ρ : ZI →+* k} {u t : k} {X Y : AA}
open ReciprocalSums.EllipticCurves.Good (add_from_distinct)
open ReciprocalSums.EllipticCurves.Inert (Specializes)
def residueRoot (u t x : k) : Prop := x=0 ∨ x=u ∨ x=t

theorem branch_smooth {x : k} (hd : (E u t).Δ≠0) (hx : residueRoot u t x) :
    (E u t).Nonsingular x 0 := by
  rw [←Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation]
  rcases hx with h|h|h <;> rw [h] <;> ring

def br {x : k} (hd : (E u t).Δ≠0) (hx : residueRoot u t x) : Points u t :=
  .some x 0 (branch_smooth hd hx)

theorem br_double {x : k} (hd : (E u t).Δ≠0) (hx : residueRoot u t x) :
    br hd hx+br hd hx=0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem branches (hd : (E u t).Δ≠0) {P : Points u t} (hz : (2:ℕ) • P=0) :
    P=0 ∨ ∃ x, ∃ hx : residueRoot u t x, P=br hd hx := by
  have hn : (2:k)≠0 := by
    intro h
    have h' : (16:k)=0 := by rw [show (16:k)=2^4 by ring,h];norm_num
    exact hd (by rw [discriminant,h',zero_mul,zero_mul,zero_mul])
  rw [two_smul] at hz
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have he := eq_neg_of_add_eq_zero_left hz
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := (mul_eq_zero.mp
      (show (2:k)*y=0 by linear_combination he.2)).resolve_left hn
    subst y
    have hh : residueRoot u t x := by
      simpa [mul_eq_zero,sub_eq_zero,or_assoc,residueRoot] using (equation.mp h.1).symm
    exact Or.inr ⟨x,hh,rfl⟩

theorem branches_map (hx : Sp ρ X u) (hy : Sp ρ Y t) (hd : (E X Y).Δ≠0) (he : (E u t).Δ≠0)
    {x : AA} (h : residueRoot X Y x) :
    ∃ y : k, ∃ g : residueRoot u t y, Carries ρ (br hd h) (br he g) := by
  rcases h with h|h|h <;> subst x
  · exact ⟨0,Or.inl rfl,at_affine (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩
  · exact ⟨u,Or.inr (Or.inl rfl),at_affine hx (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩
  · exact ⟨t,Or.inr (Or.inr rfl),at_affine hy (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩

theorem shifts (hx : Sp ρ X u) (hd : (E X Y).Δ≠0) (he : (E u t).Δ≠0)
    (f : Points X Y → Points u t) (hf : ∀ x, Carries ρ x (f x)) (P : Points u t) :
    ∃ t : Points X Y, t+t=0 ∧ f t≠0 ∧ f t≠P := by
  have h₀ : f (br hd (Or.inl rfl : residueRoot X Y 0))=br he (Or.inl rfl : residueRoot u t 0) :=
    (hf _).unique (at_affine (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _)
  have h₁ : f (br hd (Or.inr (Or.inl rfl) : residueRoot X Y X))=
      br he (Or.inr (Or.inl rfl) : residueRoot u t u) :=
    (hf _).unique (at_affine hx (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _)
  by_cases h : br he (Or.inl rfl : residueRoot u t 0)=P
  · refine ⟨_,br_double hd (Or.inr (Or.inl rfl) : residueRoot X Y X),?_,?_⟩
    · rw [h₁]; exact Affine.Point.some_ne_zero _
    · rw [h₁,←h]
      have hu : u≠0 := fun hu => he (by simp [discriminant,hu])
      exact fun hz => hu (Affine.Point.some.inj hz).1
  refine ⟨_,br_double hd (Or.inl rfl : residueRoot X Y 0),?_,?_⟩
  · rw [h₀]; exact Affine.Point.some_ne_zero _
  · rw [h₀]; exact h

theorem specialization {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    (hx : Sp ρ X u) (hy : Sp ρ Y t) (hd : (E X Y).Δ≠0) (he : (E u t).Δ≠0)
    (half : ∀ x : Points X Y, ∃ y, y+y=x) :
    ∃ f : Points X Y →+ Points u t, ∀ x, Carries ρ x (f x) := by
  choose f hf using all_carried (ℓ:=ℓ) hx hy he
  have hdbl (x) : f (x+x)=f x+f x := (hf _).unique ((hf x).double hx hy)
  have hadd (x y) (hne : f x≠f y) : f (x+y)=f x+f y :=
    (hf _).unique ((hf x).plus (hf y) hx hy hne)
  exact ⟨⟨⟨f,(hf _).unique (at_infinity ρ X Y u t)⟩,
    add_from_distinct f hdbl hadd half (shifts hx hd he f hf)⟩,hf⟩

theorem branches_lift (hx : Sp ρ X u) (hy : Sp ρ Y t) (hd : (E X Y).Δ≠0) (he : (E u t).Δ≠0)
    {y : k} (h : residueRoot u t y) :
    ∃ x : AA, ∃ g : residueRoot X Y x, Carries ρ (br hd g) (br he h) := by
  rcases h with h|h|h <;> subst y
  · exact ⟨0,Or.inl rfl,at_affine (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩
  · exact ⟨X,Or.inr (Or.inl rfl),at_affine hx (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩
  · exact ⟨Y,Or.inr (Or.inr rfl),at_affine hy (ReciprocalSums.EllipticCurves.Good.Sp.zero ρ) _ _⟩

theorem exact_two (hx : Sp ρ X u) (hy : Sp ρ Y t) (hd : (E X Y).Δ≠0) (he : (E u t).Δ≠0)
    {f : Points X Y →+ Points u t} (hf : ∀ x, Carries ρ x (f x)) :
    Specializes f := by
  constructor
  · intro x h2 h0
    rcases branches hd h2 with h|⟨a,ha,h⟩
    · exact h
    obtain ⟨b,hb,h'⟩ := branches_map hx hy hd he ha
    rw [h] at h0
    exact (Affine.Point.some_ne_zero _ (((hf _).unique h').symm.trans h0)).elim
  · intro y h2
    rcases branches he h2 with rfl|⟨b,hb,rfl⟩
    · exact ⟨0,smul_zero _,map_zero _⟩
    obtain ⟨a,ha,h'⟩ := branches_lift hx hy hd he hb
    exact ⟨br hd ha,by rw [two_smul,br_double],(hf _).unique h'⟩

end ReciprocalSums.CrossPrime.Triad
