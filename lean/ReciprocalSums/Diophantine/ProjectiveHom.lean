import ReciprocalSums.Diophantine.PrimitiveProjective

/-! Two primitive lifts of the same point differ by a unit;
this yields a unique specialization independent of all choices. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical WeierstrassCurve.Projective

variable {k : Type} [Field k] {ρ : ZI →+* k} {u : k} {X : AA}

theorem affine_eq {W : Projective k} {p q : Fin 3 → k}
    (hp : W.Nonsingular p) (hq : W.Nonsingular q)
    (he : Projective.Point.toAffine W p=Projective.Point.toAffine W q) : p≈q := by
  by_cases hz : p 2=0
  · by_cases hz' : q 2=0
    · exact Projective.equiv_of_Z_eq_zero hp hq hz hz'
    rw [Projective.Point.toAffine_of_Z_eq_zero hz,Projective.Point.toAffine_of_Z_ne_zero hq hz'] at he
    exact (Affine.Point.some_ne_zero _ he.symm).elim
  by_cases hz' : q 2=0
  · rw [Projective.Point.toAffine_of_Z_ne_zero hp hz,Projective.Point.toAffine_of_Z_eq_zero hz'] at he
    exact (Affine.Point.some_ne_zero _ he).elim
  rw [Projective.Point.toAffine_of_Z_ne_zero hp hz,Projective.Point.toAffine_of_Z_ne_zero hq hz',
    Affine.Point.some.injEq] at he
  exact Projective.equiv_of_X_eq_of_Y_eq hz hz'
    ((div_eq_div_iff hz hz').mp he.1) ((div_eq_div_iff hz hz').mp he.2)

theorem spec_equiv {v w : Fin 3 → store ρ} (hv : (leg u).Nonsingular (drop ρ ∘ v))
    (hw : (leg u).Nonsingular (drop ρ ∘ w)) (he : (inc ρ ∘ v)≈(inc ρ ∘ w)) :
    (drop ρ ∘ v)≈(drop ρ ∘ w) := by
  have hc (i j : Fin 3) : drop ρ (v i)*drop ρ (w j)=drop ρ (v j)*drop ρ (w i) := by
    have h₀ : v i*w j=v j*w i := by
      apply Subtype.ext
      obtain ⟨a,ha⟩ := he
      have h₁ : (a:AA)*inc ρ (w i)=inc ρ (v i) := congrFun ha i
      have h₂ : (a:AA)*inc ρ (w j)=inc ρ (v j) := congrFun ha j
      change inc ρ (v i)*inc ρ (w j)=inc ρ (v j)*inc ρ (w i)
      rw [←h₁,←h₂]
      ring
    rw [←map_mul,←map_mul,h₀]
  obtain ⟨j,hj⟩ := primitive hw
  change drop ρ (w j)≠0 at hj
  have heq : (drop ρ (v j)/drop ρ (w j)) • (drop ρ ∘ w) = drop ρ ∘ v := by
    ext i
    change _ * drop ρ (w i)=drop ρ (v i)
    rw [div_mul_eq_mul_div,div_eq_iff hj,hc]
  have hn : drop ρ (v j)/drop ρ (w j)≠0 := by
    intro h
    rw [h,zero_smul] at heq
    obtain ⟨i,hi⟩ := primitive hv
    exact hi (congrFun heq.symm i)
  exact ⟨Units.mk0 _ hn,heq⟩

theorem Carries.unique {P : Points X} {Q R : Points u}
    (h : Carries ρ P Q) (g : Carries ρ P R) : Q=R := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨w,hw,hw',he,rfl⟩ := g
  exact Projective.Point.toAffine_of_equiv (spec_equiv hv' hw' (affine_eq hv hw he.symm))

end ReciprocalSums.EllipticCurves.Good
/-! Homogeneous doubling and addition on distinct residue
classes. The common ring of coefficients is the actual place. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical WeierstrassCurve.Projective
variable {k : Type} [Field k] {ρ : ZI →+* k} {u : k} {X : AA}
    {P Q : Points X} {R S : Points u}

theorem Carries.double (h : Carries ρ P R) (hx : Sp ρ X u) :
    Carries ρ (P+P) (R+R) := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  have ha := Projective.map_dblXYZ (W':=leg M) (inc ρ) v
  have hb := Projective.map_dblXYZ (W':=leg M) (drop ρ) v
  rw [leg_map _ _ hM,←Projective.add_self] at ha
  rw [leg_map _ _ hM',←Projective.add_self] at hb
  refine ⟨(leg M).dblXYZ v,?_,?_,?_,?_⟩
  · rw [←ha]; exact Projective.nonsingular_add hv hv
  · rw [←hb]; exact Projective.nonsingular_add hv' hv'
  · rw [←ha]; exact Projective.Point.toAffine_add hv hv
  · rw [←hb]; exact Projective.Point.toAffine_add hv' hv'

theorem Carries.plus (h : Carries ρ P R) (g : Carries ρ Q S)
    (hx : Sp ρ X u) (hne : R≠S) : Carries ρ (P+Q) (R+S) := by
  obtain ⟨v,hv,hv',rfl,rfl⟩ := h
  obtain ⟨w,hw,hw',rfl,rfl⟩ := g
  obtain ⟨M,hM,hM'⟩ := lift_entry hx
  have hn : ¬(drop ρ ∘ v)≈(drop ρ ∘ w) := fun he => hne (Projective.Point.toAffine_of_equiv he)
  have hn' : ¬(inc ρ ∘ v)≈(inc ρ ∘ w) := fun he => hn (spec_equiv hv' hw' he)
  have ha := Projective.map_addXYZ (W':=leg M) (inc ρ) v w
  have hb := Projective.map_addXYZ (W':=leg M) (drop ρ) v w
  rw [leg_map _ _ hM,←Projective.add_of_not_equiv hn'] at ha
  rw [leg_map _ _ hM',←Projective.add_of_not_equiv hn] at hb
  refine ⟨(leg M).addXYZ v w,?_,?_,?_,?_⟩
  · rw [←ha]; exact Projective.nonsingular_add hv hw
  · rw [←hb]; exact Projective.nonsingular_add hv' hw'
  · rw [←ha]; exact Projective.Point.toAffine_add hv hw
  · rw [←hb]; exact Projective.Point.toAffine_add hv' hw'

end ReciprocalSums.EllipticCurves.Good
/-! Reduction of integral affine coordinates and the exact three
finite two-torsion branches of the Legendre equation. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {u : k} {X : AA}

theorem at_infinity (ρ : ZI →+* k) (X : AA) (u : k) :
    Carries ρ (0:Points X) (0:Points u) := by
  let v : Fin 3 → store ρ := ![0,1,0]
  have hv : inc ρ ∘ v=![0,1,0] := by rw [show v=![0,1,0] from rfl,Projective.comp_fin3,map_zero,map_one]
  have hr : drop ρ ∘ v=![0,1,0] := by rw [show v=![0,1,0] from rfl,Projective.comp_fin3,map_zero,map_one]
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [hv]; exact Projective.nonsingular_zero
  · rw [hr]; exact Projective.nonsingular_zero
  · rw [hv]; exact Projective.Point.toAffine_zero
  · rw [hr]; exact Projective.Point.toAffine_zero

theorem at_affine {x y : AA} {a b : k} (hx : Sp ρ x a) (hy : Sp ρ y b)
    (h : (E X).Nonsingular x y) (g : (E u).Nonsingular a b) :
    Carries ρ (.some x y h) (.some a b g) := by
  obtain ⟨A,hA,hA'⟩ := lift_entry hx
  obtain ⟨B,hB,hB'⟩ := lift_entry hy
  let v : Fin 3 → store ρ := ![A,B,1]
  have hv : inc ρ ∘ v=![x,y,1] := by
    rw [show v=![A,B,1] from rfl,Projective.comp_fin3,hA,hB,map_one]
  have hr : drop ρ ∘ v=![a,b,1] := by
    rw [show v=![A,B,1] from rfl,Projective.comp_fin3,hA',hB',map_one]
  have ha : (leg X).Nonsingular ![x,y,1] := (Projective.nonsingular_some _ _).mpr h
  have hb : (leg u).Nonsingular ![a,b,1] := (Projective.nonsingular_some _ _).mpr g
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [hv]; exact ha
  · rw [hr]; exact hb
  · rw [hv]; exact Projective.Point.toAffine_some ha
  · rw [hr]; exact Projective.Point.toAffine_some hb

def root (u x : k) : Prop := x=0 ∨ x=1 ∨ x=u

theorem branch_smooth {x : k} (hd : (E u).Δ≠0) (hx : root u x) :
    (E u).Nonsingular x 0 := by
  rw [←Affine.equation_iff_nonsingular_of_Δ_ne_zero hd,equation]
  rcases hx with h|h|h <;> rw [h] <;> ring

def br {x : k} (hd : (E u).Δ≠0) (hx : root u x) : Points u :=
  .some x 0 (branch_smooth hd hx)

theorem br_double {x : k} (hd : (E u).Δ≠0) (hx : root u x) :
    br hd hx+br hd hx=0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem branches (hd : (E u).Δ≠0) {P : Points u} (hz : (2:ℕ) • P=0) :
    P=0 ∨ ∃ x, ∃ hx : root u x, P=br hd hx := by
  have hn : (2:k)≠0 := by
    intro h
    have h' : (16:k)=0 := by rw [show (16:k)=2^4 by ring,h];norm_num
    exact hd (by rw [discriminant,h',zero_mul,zero_mul])
  rw [two_smul] at hz
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have he := eq_neg_of_add_eq_zero_left hz
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := (mul_eq_zero.mp
      (show (2:k)*y=0 by linear_combination he.2)).resolve_left hn
    subst y
    have hh : root u x := by
      simpa [mul_eq_zero,sub_eq_zero,or_assoc,root] using (equation.mp h.1).symm
    exact Or.inr ⟨x,hh,rfl⟩
end ReciprocalSums.EllipticCurves.Good
/-! The group law across the diagonal. Adding two arbitrary
geometric halves always works after a translate by one of two
nonzero rational two-torsion points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical

theorem add_from_distinct {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    (f : H → G) (double : ∀ x, f (x+x)=f x+f x)
    (add : ∀ x y, f x≠f y → f (x+y)=f x+f y)
    (half : ∀ x : H, ∃ y, y+y=x)
    (shift : ∀ x : G, ∃ t : H, t+t=0 ∧ f t≠0 ∧ f t≠x) (x y : H) :
    f (x+y)=f x+f y := by
  obtain ⟨a,rfl⟩ := half x
  obtain ⟨b,rfl⟩ := half y
  obtain ⟨c,hc,hs⟩ : ∃ c, c+c=b+b ∧ f a≠f c := by
    by_cases h : f a=f b
    · obtain ⟨t,ht,hn,hne⟩ := shift (f b)
      refine ⟨b+t,by rw [add_add_add_comm,ht,add_zero],?_⟩
      rw [add b t hne.symm,h]
      exact fun he => hn (add_left_cancel ((add_zero _).trans he)).symm
    exact ⟨b,rfl,h⟩
  rw [←hc,add_add_add_comm,double,add _ _ hs,double,double]
  abel

variable {k : Type} [Field k] {ρ : ZI →+* k} {u : k} {X : AA}

theorem branches_map (hx : Sp ρ X u) (hd : (E X).Δ≠0) (he : (E u).Δ≠0)
    {x : AA} (h : root X x) :
    ∃ y : k, ∃ g : root u y, Carries ρ (br hd h) (br he g) := by
  rcases h with h|h|h <;> subst x
  · exact ⟨0,Or.inl rfl,at_affine (Sp.zero ρ) (Sp.zero ρ) _ _⟩
  · exact ⟨1,Or.inr (Or.inl rfl),at_affine (Sp.one ρ) (Sp.zero ρ) _ _⟩
  · exact ⟨u,Or.inr (Or.inr rfl),at_affine hx (Sp.zero ρ) _ _⟩

theorem shifts (hd : (E X).Δ≠0) (he : (E u).Δ≠0)
    (f : Points X → Points u) (hf : ∀ x, Carries ρ x (f x)) (P : Points u) :
    ∃ t : Points X, t+t=0 ∧ f t≠0 ∧ f t≠P := by
  have h₀ : f (br hd (Or.inl rfl : root X 0))=br he (Or.inl rfl : root u 0) :=
    (hf _).unique (at_affine (Sp.zero ρ) (Sp.zero ρ) _ _)
  have h₁ : f (br hd (Or.inr (Or.inl rfl) : root X 1))=
      br he (Or.inr (Or.inl rfl) : root u 1) :=
    (hf _).unique (at_affine (Sp.one ρ) (Sp.zero ρ) _ _)
  by_cases h : br he (Or.inl rfl : root u 0)=P
  · refine ⟨_,br_double hd (Or.inr (Or.inl rfl) : root X 1),?_,?_⟩
    · rw [h₁]; exact Affine.Point.some_ne_zero _
    · rw [h₁,←h]
      exact fun hz => one_ne_zero (Affine.Point.some.inj hz).1
  refine ⟨_,br_double hd (Or.inl rfl : root X 0),?_,?_⟩
  · rw [h₀]; exact Affine.Point.some_ne_zero _
  · rw [h₀]; exact h

theorem specialization {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    (hx : Sp ρ X u) (hd : (E X).Δ≠0) (he : (E u).Δ≠0)
    (half : ∀ x : Points X, ∃ y, y+y=x) :
    ∃ f : Points X →+ Points u, ∀ x, Carries ρ x (f x) := by
  choose f hf using all_carried (ℓ:=ℓ) hx he
  have hdbl (x) : f (x+x)=f x+f x := (hf _).unique ((hf x).double hx)
  have hadd (x y) (hne : f x≠f y) : f (x+y)=f x+f y :=
    (hf _).unique ((hf x).plus (hf y) hx hne)
  exact ⟨⟨⟨f,(hf _).unique (at_infinity ρ X u)⟩,
    add_from_distinct f hdbl hadd half (shifts hd he f hf)⟩,hf⟩

end ReciprocalSums.EllipticCurves.Good
/-! Two-torsion is carried bijectively over the original place. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k} {u : k} {X : AA}

theorem branches_lift (hx : Sp ρ X u) (hd : (E X).Δ≠0) (he : (E u).Δ≠0)
    {y : k} (h : root u y) :
    ∃ x : AA, ∃ g : root X x, Carries ρ (br hd g) (br he h) := by
  rcases h with h|h|h <;> subst y
  · exact ⟨0,Or.inl rfl,at_affine (Sp.zero ρ) (Sp.zero ρ) _ _⟩
  · exact ⟨1,Or.inr (Or.inl rfl),at_affine (Sp.one ρ) (Sp.zero ρ) _ _⟩
  · exact ⟨X,Or.inr (Or.inr rfl),at_affine hx (Sp.zero ρ) _ _⟩

theorem exact_two (hx : Sp ρ X u) (hd : (E X).Δ≠0) (he : (E u).Δ≠0)
    {f : Points X →+ Points u} (hf : ∀ x, Carries ρ x (f x)) :
    Inert.Specializes f := by
  constructor
  · intro x h2 h0
    rcases branches hd h2 with h|⟨a,ha,h⟩
    · exact h
    obtain ⟨b,hb,h'⟩ := branches_map hx hd he ha
    rw [h] at h0
    exact (Affine.Point.some_ne_zero _ (((hf _).unique h').symm.trans h0)).elim
  · intro y h2
    rcases branches he h2 with rfl|⟨b,hb,rfl⟩
    · exact ⟨0,smul_zero _,map_zero _⟩
    obtain ⟨a,ha,h'⟩ := branches_lift hx hd he hb
    exact ⟨br hd ha,by rw [two_smul,br_double],(hf _).unique h'⟩

end ReciprocalSums.EllipticCurves.Good
