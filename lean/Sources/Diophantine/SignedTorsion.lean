import DotsSignedFiber

/-! CP233a. The two signed orders are exactly ℓ+1−a and ℓ+1+a
for the integer obtained by counting points on the original model. -/
noncomputable section
namespace DotsCurve.Inert
open AstraSelmer WeierstrassCurve TateImage
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    {u : ZMod ℓ}

theorem fixed_points (k : Type) [Field k] [CharP k ℓ] (u : ZMod ℓ) :
    Nat.card (fixed (frob k u))=Nat.card (Points u) := by
  have hp (P : Points u) : onPoints (subfield k) (m:=u) rfl P ∈ fixed (frob k u) := by
    rw [in_fixed]
    cases P with
    | zero => rfl
    | some x y h =>
      apply (Affine.Point.some.injEq ..).mpr
      exact ⟨from_base k x,from_base k y⟩
  let f : Points u → fixed (frob k u) := fun P => ⟨_,hp P⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun _ _ h => onPoints_injective (subfield k) rfl
    (congrArg Subtype.val h),?_⟩
  rintro ⟨P,hP⟩
  rw [in_fixed] at hP
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have he : x^ℓ=x ∧ y^ℓ=y := (Affine.Point.some.inj hP)
    obtain ⟨x',rfl⟩ := fixed_of_frobenius he.1
    obtain ⟨y',rfl⟩ := fixed_of_frobenius he.2
    exact ⟨.some x' y' ((nonsingular_map (subfield k) rfl _ _).mp h),rfl⟩

theorem signed_sizes [IsAlgClosed k] {m : ℚ} {a : ℕ} {r s : ℤ}
    (hd : (E (subfield k (muBar m ℓ))).Δ≠0)
    (hp : Thin (fixed (frob k (muBar m ℓ))))
    (hm : Thin (fixed (-frob k (muBar m ℓ))))
    (hr : (ℓ:ℤ)+1=2^a*r) (hs : pointTrace m ℓ=2^a*s)
    (hi : IdentityAt (frob k (muBar m ℓ)) a) :
    Analyzer (frob k (muBar m ℓ)) a r s := by
  obtain ⟨fp,fm,ht⟩ := signs_total hd
  have he : Nat.card (fixed (frob k (muBar m ℓ)))=pointCount m ℓ :=
    fixed_points k (muBar m ℓ)
  rw [pointTrace] at hs
  rw [he] at ht
  refine ⟨⟨fp,hp,?_⟩,⟨fm,hm,?_⟩,hi⟩
  · rw [he,mul_sub,←hr,←hs]
    omega
  · rw [mul_add,←hr,←hs]
    omega

end DotsCurve.Inert
#print axioms DotsCurve.Inert.fixed_points
#print axioms DotsCurve.Inert.signed_sizes
/-! CP233b. A single moving four-torsion point is enough for each sign.
Transfer onto all residual dyadic torsion uses only two-torsion
and divisibility of the geometric source. -/
noncomputable section
namespace DotsCurve.Inert
open AddSubgroup
open scoped Classical

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {F : G →+ G} {P : G}

theorem thin_of_moving (hc : Nat.card (tors G 2)=4)
    (hi : ∀ x : G, (2:ℕ) • x=0 → F x=x)
    (hP : (4:ℕ) • P=0) (hn : F P≠P) : Thin (fixed F) := by
  have hcard : Nat.card (tors (fixed F) 2)=4 := by
    let e : tors (fixed F) 2 ≃ tors G 2 :=
      { toFun := fun z => ⟨z.val.val,congrArg Subtype.val (in_tors.mp z.property)⟩
        invFun := fun x => ⟨⟨x.val,in_fixed.mpr (hi _ x.property)⟩,
          in_tors.mpr (Subtype.ext (in_tors.mp x.property))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,hc]
  refine ⟨hcard,?_⟩
  have ht : (2:ℕ) • (2:ℕ) • P=0 := by rw [←mul_smul];exact hP
  let t : fixed F := ⟨(2:ℕ) • P,in_fixed.mpr (hi _ ht)⟩
  let A := (highest (fixed F) 2).range
  have hn' : t∉A := by
    rintro ⟨x,hx⟩
    have he : (2:ℕ) • x.val.val=(2:ℕ) • P := congrArg Subtype.val hx
    have hu := hi (x.val.val-P) (by rw [smul_sub,he,sub_self])
    rw [map_sub,in_fixed.mp x.val.property,sub_right_inj] at hu
    exact hn hu
  have hl : A ≤ tors (fixed F) 2 := highest_le _ _
  have hne : A ≠ tors (fixed F) 2 :=
    fun h => hn' (h.symm ▸ (show t ∈ tors (fixed F) 2 from in_tors.mpr (Subtype.ext ht)))
  let _ : Finite (tors (fixed F) 2) := (Nat.card_ne_zero.mp (by omega :
    Nat.card (tors (fixed F) 2)≠0)).2
  have hlt : Nat.card A < 4 := by
    rw [←hcard]
    exact AddSubgroup.card_lt_of_lt (lt_of_le_of_ne hl hne)
  have hd := relIndex_mul_card A (tors (fixed F) 2)
  rw [inf_eq_left.mpr hl,hcard] at hd
  have hv : Nat.card A ∣ 4 := ⟨_,(mul_comm _ _).trans hd |>.symm⟩
  have h₃ : Nat.card A≠3 := fun hh => (by decide : ¬(3:ℕ)∣4) (hh ▸ hv)
  have hb : Nat.card A ≤ 2 := by omega
  change Nat.card (tors (fixed F) (2*2)) ≤ _
  rw [growth,hcard]
  exact Nat.mul_le_mul_right 4 hb

structure Specializes (f : H →+ G) : Prop where
  injects : ∀ x, (2:ℕ) • x=0 → f x=0 → x=0
  lifts : ∀ y, (2:ℕ) • y=0 → ∃ x, (2:ℕ) • x=0 ∧ f x=y

variable {f : H →+ G}

theorem Specializes.inj_tors (h : Specializes f) {x : H}
    (a : ℕ) (hx : (2^a:ℕ) • x=0) (hz : f x=0) : x=0 := by
  induction a generalizing x with
  | zero => simpa using hx
  | succ a ih =>
    rw [pow_succ,←smul_smul] at hx
    exact h.injects x (ih hx (by rw [map_nsmul,hz,smul_zero])) hz

theorem Specializes.lift_tors (h : Specializes f) (half : ∀ x : H, ∃ y, y+y=x)
    (a : ℕ) (y : G) (hy : (2^a:ℕ) • y=0) : ∃ x, (2^a:ℕ) • x=0 ∧ f x=y := by
  induction a generalizing y with
  | zero =>
    have h₀ : y=0 := by simpa using hy
    exact ⟨0,smul_zero _,(map_zero _).trans h₀.symm⟩
  | succ a ih =>
    rw [pow_succ,←smul_smul] at hy
    obtain ⟨x,hx,hxy⟩ := ih _ hy
    obtain ⟨v,hv⟩ := half x
    obtain ⟨w,hw,he⟩ := h.lifts (y-f v)
      (by rw [smul_sub,←map_nsmul,two_smul ℕ v,hv,hxy,sub_self])
    exact ⟨v+w,by rw [pow_succ,←smul_smul,smul_add,hw,add_zero,two_smul,hv,hx],
      by rw [map_add,he,add_sub_cancel]⟩

end DotsCurve.Inert
#print axioms DotsCurve.Inert.thin_of_moving
#print axioms DotsCurve.Inert.Specializes.lift_tors
/-! CP233c. A specialization injective and surjective on two-torsion
gives both thin signs for an actual counted Frobenius congruent
to the chosen real conjugation mod 4. -/
noncomputable section
namespace DotsCurve.Inert
open AstraSelmer G5.AstraTate G5.AstraShear TateImage
open scoped Classical

variable {G : Type*} [AddCommGroup G] {F : G →+ G}
    {K a p b ℓ : ℕ} {m ε : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)}
    {f : Geom m →+ G} {τ γ : Γ ℚ}

theorem Specializes.two (h : Specializes f) (s : Sample K ε m) :
    Nat.card (tors G 2)=4 := by
  have hc : Nat.card {X : Geom m // X+X=0}=4 :=
    torsion_card ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
      ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  have he (X : {X : Geom m // X+X=0}) : f X.val ∈ tors G 2 := by
    rw [in_tors,two_smul,←map_add,X.property,map_zero]
  let e : {X : Geom m // X+X=0} → tors G 2 := fun X => ⟨_,he X⟩
  rw [←hc]
  symm
  apply Nat.card_eq_of_bijective e
  refine ⟨?_,?_⟩
  · intro x y hxy
    apply Subtype.ext
    rw [←sub_eq_zero]
    exact h.injects _ (by rw [smul_sub,two_smul,two_smul,x.property,y.property,sub_zero])
      (by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val hxy)
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,hxy⟩ := h.lifts y hy
    rw [two_smul] at hx
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

theorem Specializes.fixed (h : Specializes f) (s : Sample K ε m)
    (hh : ∀ x, f (act m γ x)=F (f x)) (x : G) (hx : (2:ℕ) • x=0) :
    F x=x := by
  obtain ⟨y,hy,rfl⟩ := h.lifts x hx
  rw [two_smul] at hy
  rw [←hh,geom_fixed_of_two s.gates.1.ne' s.gates.2.1.ne _ hy γ]

theorem Specializes.identity (h : Specializes f) (s : Sample K ε m)
    (aux : Auxiliary U χ τ p a b ℓ γ) (hh : ∀ x, f (act m γ x)=F (f x)) :
    IdentityAt F a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := h.lift_tors (sample_frame s).half _ _ hx
  rw [←hh,←hh,←act_mul,←pow_two,aux.fixed y hy]

theorem Specializes.signs (h : Specializes f) (s : Sample K ε m)
    (real : RealConj τ) (ha : 2≤a) (aux : Auxiliary U χ τ p a b ℓ γ)
    (hh : ∀ x, f (act m γ x)=F (f x)) :
    Thin (Inert.fixed F) ∧ Thin (Inert.fixed (-F)) := by
  obtain ⟨P,Q,_,_,hP,hQ,-⟩ := sample_four s
  obtain ⟨hP',hQ'⟩ := real.four s hP hQ
  have h₀ : (2:ℕ) • axis0 s=0 := by rw [two_smul]; exact (sample_frame s).p2
  have h₁ : (2:ℕ) • axis1 s=0 := by rw [two_smul]; exact (sample_frame s).q2
  have p4 : (4:ℕ) • P=0 := by rw [show (4:ℕ)=2*2 by rfl,←smul_smul,two_smul ℕ P,hP,h₀]
  have q4 : (4:ℕ) • Q=0 := by rw [show (4:ℕ)=2*2 by rfl,←smul_smul,two_smul ℕ Q,hQ,h₁]
  have hc (X : Geom m) (hX : (4:ℕ) • X=0) : F (f X)=f (act m τ X) := by
    have hd : (4:ℕ) ∣ 2^a := Nat.pow_dvd_pow 2 ha
    rw [←hh,close_action aux.close _ (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hX) hd))]
  refine ⟨thin_of_moving (h.two s) (h.fixed s hh) (P:=f P) (by rw [←map_nsmul,p4,map_zero]) ?_,
    thin_of_moving (h.two s) ?_ (P:=f Q) (by rw [←map_nsmul,q4,map_zero]) ?_⟩
  · rw [hc P p4,hP',map_add]
    intro he
    have hzero := add_left_cancel (he.trans (add_zero _).symm)
    exact (sample_frame s).pn (h.injects _ h₀ hzero)
  · intro x hx
    rw [AddMonoidHom.neg_apply,h.fixed s hh x hx]
    rw [two_smul] at hx
    exact (eq_neg_of_add_eq_zero_left hx).symm
  · rw [AddMonoidHom.neg_apply,hc Q q4,hQ']
    intro he
    have hzero : f (axis1 s)=0 := by
      rw [←hQ,map_add]
      exact neg_eq_iff_add_eq_zero.mp he
    exact (sample_frame s).qn (h.injects _ h₁ hzero)

end DotsCurve.Inert
#print axioms DotsCurve.Inert.Specializes.signs
#print axioms DotsCurve.Inert.Specializes.identity