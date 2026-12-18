import AstraQuadratic

/-!
# Restriction of quadratic Kummer characters

We use Mathlib's map of absolute Galois groups, including its choice of
embedding of algebraic closures.  The resulting character is independent
of how the corresponding square root was chosen.
-/
noncomputable section
namespace AstraSelmer
variable {k L : Type*} [Field k] [Field L]

/-- The Krull-continuous map supplied by Mathlib, unpacked on automorphisms. -/
def resGal (f : k →+* L) : Γ L →ₜ* Γ k := Field.absoluteGaloisGroup.map f

/-- One embedding of algebraic closures works for every automorphism and
every element simultaneously. -/
theorem compatible (f : k →+* L) :
    ∃ i : Ω k →+* Ω L,
      (∀ x, i (ι k x) = ι L (f x)) ∧
      (∀ (σ : Γ L) (r : Ω k), i ((resGal f σ) r) = σ (i r)) := by
  let : Algebra k L := f.toAlgebra
  let g : Ω k →ₐ[k] Ω L := IsAlgClosed.lift
  let : Algebra (Ω k) (Ω L) := g.toAlgebra
  refine ⟨g.toRingHom,fun x => ?_,fun σ r => ?_⟩
  · exact g.commutes x
  · exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) (Ω k) r

def restrict (f : k →+* L) : Quad k →* Quad L where
  toFun χ := χ.comp (resGal f)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem Cuts.restrict {a : k} {χ : Quad k} (h : Cuts a χ) (f : k →+* L) :
    Cuts (f a) (AstraSelmer.restrict f χ) := by
  obtain ⟨r,hr,he,hσ⟩ := h
  obtain ⟨i,hi,hι⟩ := compatible f
  refine ⟨i r,fun h => hr (i.injective (h.trans (map_zero i).symm)),
    by rw [←map_pow,he,hi],fun σ => ?_⟩
  change σ (i r) = sign (Ω L) (χ (resGal f σ)) * i r
  rw [←hι,hσ,map_mul,map_sign]

variable [CharZero k] [CharZero L]

/-- Square classes in the multiplicative group of the field. -/
abbrev Square (k : Type*) [Field k] := kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range

def character (a : kˣ) : Quad k := Classical.choose (cuts_exists a.ne_zero)

theorem cuts_character (a : kˣ) : Cuts (a:k) (character a) :=
  Classical.choose_spec (cuts_exists a.ne_zero)

theorem character_eq (a b : kˣ) : character a = character b ↔ IsSquare ((a:k)/(b:k)) :=
  (cuts_character a).eq_iff (cuts_character b)

omit [CharZero k] in
theorem square_eq (a b : kˣ) :
    (QuotientGroup.mk a : Square k) = QuotientGroup.mk b ↔ IsSquare ((a:k)/(b:k)) := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c,hc⟩
    refine (isSquare_iff_exists_sq _).mpr ⟨(c:k),?_⟩
    rw [←Units.val_pow_eq_pow_val]
    change (a:k)/(b:k) = ↑(powMonoidHom 2 c)
    rw [hc]
    simp [div_eq_mul_inv]
  · intro h
    obtain ⟨c,hc⟩ := (isSquare_iff_exists_sq _).mp h
    have hn : c ≠ 0 := by
      intro he
      exact div_ne_zero a.ne_zero b.ne_zero (by rw [hc,he]; ring)
    refine ⟨Units.mk0 c hn,Units.ext ?_⟩
    change ↑((Units.mk0 c hn)^2) = (↑(a/b) : k)
    rw [Units.val_pow_eq_pow_val,Units.val_mk0,←hc]
    simp [div_eq_mul_inv]

def charHom (k : Type*) [Field k] [CharZero k] : kˣ →* Quad k where
  toFun := character
  map_one' := ((cuts_character (1:kˣ)).eq_iff cuts_one).mpr (by simp [IsSquare.one])
  map_mul' a b :=
    ((cuts_character (a*b)).eq_iff ((cuts_character a).mul (cuts_character b))).mpr
      (by rw [Units.val_mul,div_self (mul_ne_zero a.ne_zero b.ne_zero)]; exact IsSquare.one)

def squareHom (k : Type*) [Field k] [CharZero k] : Square k →* Quad k :=
  QuotientGroup.lift _ (charHom k) (by
    rintro a ⟨c,rfl⟩
    change charHom k (c^2) = 1
    rw [map_pow,pow_two]
    apply ContinuousMonoidHom.ext
    intro σ
    change charHom k c σ * charHom k c σ = 1
    exact Int.units_mul_self _)

theorem squareHom_mk (a : kˣ) : squareHom k (QuotientGroup.mk a) = character a := rfl

theorem squareHom_bijective (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (squareHom k) := by
  constructor
  · intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b => rw [squareHom_mk,squareHom_mk,character_eq,square_eq]; exact id
  · intro χ
    obtain ⟨a,ha⟩ := character_surjective χ
    refine ⟨QuotientGroup.mk (Units.mk0 a ha.ne),?_⟩
    rw [squareHom_mk]
    exact ((cuts_character _).eq_iff ha).mpr (by rw [Units.val_mk0,div_self ha.ne]; exact IsSquare.one)

/-- Kummer theory with trivial μ₂, including the continuity condition. -/
def squareEquiv (k : Type*) [Field k] [CharZero k] : Square k ≃* Quad k :=
  MulEquiv.ofBijective (squareHom k) (squareHom_bijective k)

end AstraSelmer
#print axioms AstraSelmer.compatible
#print axioms AstraSelmer.Cuts.restrict
#print axioms AstraSelmer.squareEquiv
