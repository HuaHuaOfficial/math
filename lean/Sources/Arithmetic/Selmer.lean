import AstraRestriction
import AstraCoboundary

/-!
# Split two-Selmer group via Krull-continuous Galois characters

The local condition is the vanishing of the geometric cocycle class.
Restriction uses the same global character pair at all places.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve
open scoped Classical

section Field
variable {k : Type*} [Field k] [CharZero k] {m : k} {hm : m≠0} {hl : m≠1}
  {χ ψ χ' ψ' : Quad k}

omit [CharZero k] in
theorem quad_inv (χ : Quad k) : χ⁻¹ = χ := by
  apply ContinuousMonoidHom.ext
  intro σ
  exact Int.units_inv_eq_self (χ σ)

theorem Trivial.mul (h : Trivial hm hl χ ψ) (g : Trivial hm hl χ' ψ') :
    Trivial hm hl (χ*χ') (ψ*ψ') := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := g
  refine ⟨P+Q,fun σ => ?_⟩
  rw [act_add,hP,hQ,add_add_add_comm]
  congr 1
  exact (torsion_mul _ _ _ _ _ _).symm

theorem trivial_one : Trivial hm hl 1 1 := by
  refine ⟨0,fun σ => ?_⟩
  change act m σ 0 = 0 + torsion _ _ 1 1
  rw [act_zero,tor11,zero_add]

def trivialSub (hm : m≠0) (hl : m≠1) : Subgroup (Quad k × Quad k) where
  carrier := {z | Trivial hm hl z.1 z.2}
  one_mem' := trivial_one
  mul_mem' := fun h g => Trivial.mul h g
  inv_mem' := by
    rintro ⟨χ,ψ⟩ h
    change Trivial hm hl χ⁻¹ ψ⁻¹
    rw [quad_inv,quad_inv]
    exact h

theorem trivialSub_iff (hm : m≠0) (hl : m≠1) (z : Quad k × Quad k) :
    z ∈ trivialSub hm hl ↔ Trivial hm hl z.1 z.2 := Iff.rfl
end Field

section Global
variable {m a b : ℚ} {χ ψ : Quad ℚ} (hm : m≠0) (hl : m≠1)

def localSub (K : Type) [Field K] [CharZero K] : Subgroup (Quad ℚ × Quad ℚ) :=
  let φ := restrict (Rat.castHom K)
  let h0 : (m:K)≠0 := Rat.cast_ne_zero.mpr hm
  let h1 : (m:K)≠1 := by exact_mod_cast hl
  (trivialSub h0 h1).comap (φ.prodMap φ)

/-- The real and every finite place, with no conditions omitted. -/
def SelmerSub : Subgroup (Quad ℚ × Quad ℚ) where
  carrier := { z | z ∈ localSub hm hl ℝ ∧
    ∀ (p : ℕ) [Fact p.Prime], z ∈ localSub hm hl ℚ_[p] }
  one_mem' := ⟨(localSub hm hl ℝ).one_mem,fun p _ => (localSub hm hl ℚ_[p]).one_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨(localSub hm hl ℝ).mul_mem hx hy,
      fun p _ => (localSub hm hl ℚ_[p]).mul_mem (fx p) (fy p)⟩
  inv_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨(localSub hm hl ℝ).inv_mem hx,
      fun p _ => (localSub hm hl ℚ_[p]).inv_mem (fx p)⟩

theorem local_iff (K : Type) [Field K] [CharZero K] (hχ : Cuts a χ) (hψ : Cuts b ψ) :
    Cover (m:K) (a:K) (b:K) ↔ (χ,ψ) ∈ localSub hm hl K :=
  cover_iff_trivial (Rat.cast_ne_zero.mpr hm) (by exact_mod_cast hl)
    (hχ.restrict (Rat.castHom K)) (hψ.restrict (Rat.castHom K))

theorem every_iff (hχ : Cuts a χ) (hψ : Cuts b ψ) :
    Every m a b ↔ (χ,ψ) ∈ SelmerSub hm hl := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨(local_iff hm hl ℝ hχ hψ).mp h,
      fun p _ => (local_iff hm hl ℚ_[p] hχ hψ).mp (h' p)⟩
  · rintro ⟨h,h'⟩
    exact ⟨(local_iff hm hl ℝ hχ hψ).mpr h,
      fun p _ => (local_iff hm hl ℚ_[p] hχ hψ).mpr (h' p)⟩

def ofRep (z : PairRep m) : SelmerSub hm hl :=
  let x := Units.mk0 z.val.1 z.property.1
  let y := Units.mk0 z.val.2 z.property.2.1
  ⟨(character x,character y),
    (every_iff hm hl (cuts_character x) (cuts_character y)).mp z.property.2.2⟩

theorem ofRep_eq (x y : PairRep m) :
    ofRep hm hl x = ofRep hm hl y ↔ (relation m).r x y := by
  rw [Subtype.ext_iff]
  unfold ofRep
  dsimp only
  rw [Prod.mk.injEq,character_eq,character_eq]
  rfl

def toSelmer : Classes m → SelmerSub hm hl :=
  Quotient.lift (ofRep hm hl) (fun x y h => (ofRep_eq hm hl x y).mpr h)

theorem toSelmer_bijective : Function.Bijective (toSelmer hm hl) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    exact Quotient.sound ((ofRep_eq hm hl u v).mp h)
  rintro ⟨⟨χ,ψ⟩,h⟩
  obtain ⟨a,ha⟩ := character_surjective χ
  obtain ⟨b,hb⟩ := character_surjective ψ
  let z : PairRep m := ⟨(a,b),ha.ne,hb.ne,(every_iff hm hl ha hb).mpr h⟩
  refine ⟨Quotient.mk (relation m) z,Subtype.ext ?_⟩
  change (character (Units.mk0 a ha.ne),character (Units.mk0 b hb.ne))=(χ,ψ)
  rw [Prod.mk.injEq]
  exact ⟨((cuts_character _).eq_iff ha).mpr (by rw [Units.val_mk0,div_self ha.ne]; exact IsSquare.one),
    ((cuts_character _).eq_iff hb).mpr (by rw [Units.val_mk0,div_self hb.ne]; exact IsSquare.one)⟩

def classesEquiv : Classes m ≃ SelmerSub hm hl :=
  Equiv.ofBijective _ (toSelmer_bijective hm hl)

theorem selmer_card : Nat.card (SelmerSub hm hl) = Nat.card (Classes m) :=
  Nat.card_congr (classesEquiv hm hl).symm

theorem trivial_le_selmer : trivialSub hm hl ≤ SelmerSub hm hl := by
  rintro ⟨χ,ψ⟩ h
  obtain ⟨a,ha⟩ := character_surjective χ
  obtain ⟨b,hb⟩ := character_surjective ψ
  exact (every_iff hm hl ha hb).mp
    (Every.of_cover ((cover_iff_trivial hm hl ha hb).mpr h))

theorem selmer_eight (h : Nat.card (Classes m) = 8) :
    Nat.card (SelmerSub hm hl) = 8 := (selmer_card hm hl).trans h

end Global
end AstraSelmer

#print axioms AstraSelmer.every_iff
#print axioms AstraSelmer.classesEquiv
#print axioms AstraSelmer.trivial_le_selmer
#print axioms AstraSelmer.selmer_eight
