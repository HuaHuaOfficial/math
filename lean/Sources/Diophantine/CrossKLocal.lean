import DotsCrossKSign

/-! The actual class group of the given model and the restrictions
induced by the actual embeddings of the algebraic closures.  In
particular there is no abstract quotient in place of the Selmer group. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk WeierstrassCurve
open AstraSelmer (Ω Γ ι Quad Cuts emb_zero restrict over_base closureMap)
open scoped Classical

section Natural
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
    {α β : k} {A B : L}

theorem transport_tor (f : k →+* L) (h : f α=A) (g : f β=B)
    (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (ha' : A≠0) (hb' : B≠0) (hab' : A≠B) (u v : ℤˣ) :
    onPoints f (model_map f h g) (torsion ha hb hab u v) = torsion ha' hb' hab' u v := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl
  · rw [tor11,tor11,onPoints_zero]
  · rw [tor1n,tor1n,T₀,T₀,onPoints_some,Affine.Point.some.injEq]; exact ⟨map_zero f,map_zero f⟩
  · rw [torn1,torn1,Ta,Ta,onPoints_some,Affine.Point.some.injEq]; exact ⟨h,map_zero f⟩
  · rw [tornn,tornn,Tb,Tb,onPoints_some,Affine.Point.some.injEq]; exact ⟨g,map_zero f⟩

end Natural

abbrev tri (α β : ℚ) : Presentation (E α β) where
  globalCurve := E (ι ℚ α) (ι ℚ β)
  global_eq := model_map (ι ℚ) rfl rfl
  localCurve k _ _ := E (ι k ((Rat.castHom k) α)) (ι k ((Rat.castHom k) β))
  local_eq k _ _ := model_map ((ι k).comp (Rat.castHom k)) rfl rfl

abbrev Sel (α β : ℚ) := ↥(sel (tri α β) 2)
abbrev Sha (α β : ℚ) := ↥(shaP (tri α β) 2)

variable {α β x y : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
  {χ ψ : Quad ℚ}

theorem localZ (k : Type) [Field k] [CharZero k] (χ ψ : Quad ℚ) :
    restrictZ (tri α β) k (signZ ha hb hab (χ,ψ)) =
      signZ (show (α:k)≠0 from Rat.cast_ne_zero.mpr ha) (show (β:k)≠0 from Rat.cast_ne_zero.mpr hb)
        ((Rat.castHom k).injective.ne hab) (restrict (Rat.castHom k) χ,restrict (Rat.castHom k) ψ) := by
  apply Subtype.ext
  funext σ
  exact transport_tor (closureMap (Rat.castHom k)) (over_base _ α) (over_base _ β)
    (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)
    (emb_zero (show (α:k)≠0 from Rat.cast_ne_zero.mpr ha))
    (emb_zero (show (β:k)≠0 from Rat.cast_ne_zero.mpr hb))
    ((ι k).injective.ne ((Rat.castHom k).injective.ne hab))
    (χ (AstraSelmer.resGal (Rat.castHom k) σ)) (ψ (AstraSelmer.resGal (Rat.castHom k) σ))

theorem local_class (k : Type) [Field k] [CharZero k] (hx : Cuts x χ) (hy : Cuts y ψ) :
    cl (local_stable (tri α β) k) (restrictZ (tri α β) k (signZ ha hb hab (χ,ψ))) = 0 ↔
      SplitChart (α:k) (β:k) (x:k) (y:k) := by
  rw [localZ]
  exact (split_iff_class _ _ _ (hx.restrict (Rat.castHom k)) (hy.restrict (Rat.castHom k))).symm

def z2 (z : Quad ℚ × Quad ℚ) : torsionZ (tri α β) 2 :=
  ⟨signZ ha hb hab z,by
    change (2:ℕ) • signZ ha hb hab z=0
    rw [two_smul,signZ_two]⟩

def encode (z : Quad ℚ × Quad ℚ) : torsionH (tri α β) 2 :=
  torsionClass (tri α β) 2 (z2 ha hb hab z)

theorem encode_apply (z : Quad ℚ × Quad ℚ) :
    forgetP (tri α β) 2 (encode ha hb hab z) = cl (stable α β) (signZ ha hb hab z) := rfl

include ha hb hab in
theorem class_injective : Function.Injective (torsionClass (tri α β) 2) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨Q,hQ,hf'⟩ := (class_zero _ _ f).mp hf
  rw [two_smul] at hQ
  apply Subtype.ext
  rw [←hf']
  apply Subtype.ext
  funext σ
  exact sub_eq_zero.mpr (geom_fixed_of_two ha hb hab Q hQ σ)

theorem encode_bijective : Function.Bijective (encode ha hb hab) := by
  constructor
  · intro z w h
    apply signZ_injective ha hb hab
    exact congrArg Subtype.val (class_injective ha hb hab h)
  intro x
  obtain ⟨f,rfl⟩ := class_surjective _ _ x
  have hd : (2 : ℕ) • f.val = 0 := f.property
  rw [two_smul] at hd
  obtain ⟨z,hz⟩ := signZ_recover ha hb hab _ hd
  exact ⟨z,congrArg (torsionClass _ _) (show z2 ha hb hab z=f from Subtype.ext hz)⟩

theorem sel_condition (hx : Cuts x χ) (hy : Cuts y ψ) :
    encode ha hb hab (χ,ψ) ∈ sel (tri α β) 2 ↔
      SplitChart (α:ℝ) (β:ℝ) (x:ℝ) (y:ℝ) ∧
      ∀ (q : ℕ) [Fact q.Prime], SplitChart (α:ℚ_[q]) (β:ℚ_[q]) (x:ℚ_[q]) (y:ℚ_[q]) := by
  exact and_congr (local_class ha hb hab ℝ hx hy)
    (forall_congr' fun q => forall_congr' fun _ => local_class ha hb hab ℚ_[q] hx hy)

def defect (α β : ℚ) : Sel α β →+ Sha α β where
  toFun z := ⟨forgetP (tri α β) 2 z.val,z.property,by
    change (2 : ℕ) • forgetP (tri α β) 2 z.val = 0
    have hz : (2 : ℕ) • z.val = 0 := congrArg Subtype.val (sel_killed (tri α β) 2 z)
    rw [←map_nsmul,hz,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z w := Subtype.ext (map_add _ _ _)

theorem defect_val (z : Sel α β) : (defect α β z).val = forgetP (tri α β) 2 z.val := rfl

include ha hb hab in
theorem defect_surjective : Function.Surjective (defect α β) := by
  intro x
  have hx : x.val+x.val = 0 := (two_smul ℕ x.val).symm.trans x.property.2
  obtain ⟨f,hf⟩ := cl_surjective x.val
  rw [←hf,←map_add] at hx
  obtain ⟨P,hP⟩ := (cl_zero_iff _).mp hx
  have hP' : boundary (global_stable (tri α β)) P=f+f := Subtype.ext (funext hP)
  obtain ⟨Q,hQ⟩ := halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) P
  have htwo : f - boundary (global_stable (tri α β)) Q +
      (f - boundary (global_stable (tri α β)) Q) = 0 := by
    erw [sub_add_sub_comm,←map_add,hQ,hP',sub_self]
  obtain ⟨z,hz⟩ := signZ_recover ha hb hab _ htwo
  have he : forgetP (tri α β) 2 (encode ha hb hab z) = x.val := by
    change cl (global_stable (tri α β)) (signZ ha hb hab z) = x.val
    erw [hz,map_sub,cl_boundary,sub_zero,hf]
  have hv : encode ha hb hab z ∈ sel (tri α β) 2 := by
    change forgetP (tri α β) 2 (encode ha hb hab z) ∈ sha (tri α β)
    rw [he]
    exact x.property.1
  exact ⟨⟨_,hv⟩,Subtype.ext he⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.encode_bijective
#print axioms DotsLift.CrossPrime.Triad.sel_condition
#print axioms DotsLift.CrossPrime.Triad.defect_surjective
