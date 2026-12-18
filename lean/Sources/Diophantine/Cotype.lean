import DotsDyadic

/-! The actual finite-cotype dichotomy at p=2 in the rank-at-most-one
range. This uses an injective extension into ℚ₂/ℤ₂ and no classification
of general divisible or torsion abelian groups. -/
namespace DotsCurve
variable {S : Type} [AddCommGroup S]

private theorem tiny_eq {G : Type} [Zero G] [Finite G]
    (h : Nat.card G≤2) {x y : G} (hx : x≠0) (hy : y≠0) : x=y := by
  classical
  let _ := Fintype.ofFinite G
  by_contra hne
  have h0 : (0:G)∉({x,y}:Finset G) := by simp [Ne.symm hx,Ne.symm hy]
  have h1 : x∉({y}:Finset G) := by simp [hne]
  have he := Finset.card_le_univ ({0,x,y} : Finset G)
  rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,
    Finset.card_singleton,← Nat.card_eq_fintype_card] at he
  omega

private theorem inject_small [Finite (byTwo S).ker]
    (h2 : Nat.card (byTwo S).ker≤2) :
    ∃ g : (byTwo S).ker →+ Dyadic, ∀ x, g x=0 → x=0 := by
  classical
  let g : (byTwo S).ker →+ Dyadic :=
    { toFun := fun x => if x=0 then 0 else halfClass
      map_zero' := ite_eq_left rfl
      map_add' := by
        intro x y
        by_cases hx : x=0
        · simp [hx]
        by_cases hy : y=0
        · simp [hy]
        obtain rfl := tiny_eq h2 hx hy
        have h : x+x=0 := by
          have hh : (2:ℕ) • x.val=0 := x.property
          rw [two_smul] at hh
          exact Subtype.ext hh
        simp [h,hx,halfClass_twice] }
  refine ⟨g,fun x he => ?_⟩
  by_contra hx
  exact halfClass_nonzero ((ite_eq_right hx : (if x=0 then (0:Dyadic) else halfClass) = _).symm.trans he)

theorem embeds_dyadic [Finite (byTwo S).ker]
    (hp : TwoPrimary S) (h2 : Nat.card (byTwo S).ker≤2) :
    ∃ f : S →+ Dyadic, Function.Injective f := by
  obtain ⟨g,hg⟩ := inject_small h2
  let _ := dyadic_injective
  obtain ⟨f,hf⟩ := Module.Injective.out (byTwo S).ker.subtype.toIntLinearMap
    (fun _ _ h => Subtype.ext h) g.toIntLinearMap
  have hh (x : S) (hx : f x=0) : x=0 := by
    obtain ⟨n,h⟩ := hp x
    induction n generalizing x with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ,mul_smul] at h
      have hd : (2:ℕ) • x=0 := ih _ (by rw [map_nsmul,hx,smul_zero]) h
      let u : (byTwo S).ker := ⟨x,hd⟩
      exact congrArg Subtype.val (hg u ((hf u).symm.trans hx))
  refine ⟨f.toAddMonoidHom,fun x y he => sub_eq_zero.mp (hh (x-y) ?_)⟩
  change f x=f y at he
  rw [map_sub,he,sub_self]

private theorem exact_height [Infinite S] [Finite (byTwo S).ker]
    (hp : TwoPrimary S) (n : ℕ) :
    ∃ z : S, (2:ℕ)^n • z ≠ 0 ∧ (2:ℕ)^(n+1) • z = 0 := by
  have unbounded : ∃ y : S, (2:ℕ)^n • y ≠ 0 := by
    by_contra! h
    let _ := (layer_growth S n).1
    exact Infinite.not_finite
      (Finite.of_injective (fun y : S => (⟨y,h y⟩ : layer S n))
        (fun _ _ he => congrArg Subtype.val he))
  obtain ⟨y,hy⟩ := unbounded
  obtain ⟨k,hk⟩ := hp y
  induction k generalizing y with
  | zero =>
    have he : y=0 := by simpa using hk
    exact (hy (by rw [he,smul_zero])).elim
  | succ k ih =>
    by_cases hn : (2:ℕ)^n • ((2:ℕ) • y)=0
    · exact ⟨y,hy,by rwa [pow_succ,mul_smul]⟩
    rw [pow_succ,mul_smul] at hk
    exact ih _ hn hk

theorem surjective_dyadic [Infinite S] [Finite (byTwo S).ker]
    (hp : TwoPrimary S) (f : S →+ Dyadic) (hf : Function.Injective f) :
    Function.Surjective f := by
  intro y
  obtain ⟨n,hy⟩ := dyadic_primary y
  induction n generalizing y with
  | zero =>
    have h : y=0 := by simpa using hy
    exact ⟨0,(map_zero f).trans h.symm⟩
  | succ n ih =>
    by_cases hz : (2:ℕ)^n • y=0
    · exact ih _ hz
    obtain ⟨x,hx,hxx⟩ := exact_height hp n
    have hx' : (2:ℕ)^n • f x≠0 := by
      rw [← map_nsmul,← map_zero f]
      exact hf.ne hx
    have hxy : (2:ℕ)^n • f x=halfClass :=
      (dyadic_two_unique _ (by
        rw [← mul_smul,← pow_succ',← map_nsmul,hxx,map_zero])).resolve_left hx'
    have hyy : (2:ℕ)^n • y=halfClass :=
      (dyadic_two_unique _ (by rwa [← mul_smul,← pow_succ'])).resolve_left hz
    obtain ⟨z,hz'⟩ := ih (y-f x) (by rw [nsmul_sub,hyy,hxy,sub_self])
    exact ⟨z+x,by rw [map_add,hz',sub_add_cancel]⟩

theorem dyadic_dichotomy [Finite (byTwo S).ker]
    (hp : TwoPrimary S) (h2 : Nat.card (byTwo S).ker≤2) :
    Finite S ∨ Nonempty (S ≃+ Dyadic) := by
  by_cases h : Finite S
  · exact Or.inl h
  let _ : Infinite S := ⟨h⟩
  obtain ⟨f,hf⟩ := embeds_dyadic hp h2
  exact Or.inr ⟨AddEquiv.ofBijective f ⟨hf,surjective_dyadic hp f hf⟩⟩

end DotsCurve
#print axioms DotsCurve.embeds_dyadic
#print axioms DotsCurve.surjective_dyadic
#print axioms DotsCurve.dyadic_dichotomy
