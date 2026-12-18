import AstraHRes
import AstraKummerExact

/-!
# The two-torsion in the Tate–Shafarevich group of E_m / ℚ

Sha is defined independently of the split descent by restriction on
continuous H¹, at the real place and at every finite place.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve
open scoped Classical

section Natural
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
  (f : k →+* L) {m : k} (hm : m≠0) (hl : m≠1) (h0 : f m≠0) (h1 : f m≠1)

theorem mapGeom_torsion (u v : ℤˣ) :
    mapGeom f m (geomTor hm hl u v) = geomTor h0 h1 u v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [geomTor,T₀,T₁,Tₘ,mapGeom_some,over_base]

theorem resZ_signZ (z : Quad k × Quad k) :
    resZ f m (signZ hm hl z) = signZ h0 h1 (restrict f z.1,restrict f z.2) := by
  apply Subtype.ext
  funext σ
  rw [resZ_apply,signZ_apply,signZ_apply,mapGeom_torsion f hm hl h0 h1]
  rfl

theorem resH_kummer (z : Quad k × Quad k) :
    resH f m (kummerToH hm hl (Additive.ofMul z)) =
      kummerToH h0 h1 (Additive.ofMul (restrict f z.1,restrict f z.2)) := by
  rw [kummerToH_apply,kummerToH_apply,resH_cl,resZ_signZ f hm hl h0 h1]
end Natural

section Rational
variable {m a b : ℚ} (hm : m≠0) (hl : m≠1)

/-- Kernel of localization on continuous H¹ with coefficients in all
geometric points, independently of the two-descent. -/
def Sha (m : ℚ) : AddSubgroup (HOne m) where
  carrier := { x | resH (Rat.castHom ℝ) m x = 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], resH (Rat.castHom ℚ_[p]) m x = 0 }
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨by rw [map_add,hx,hy,zero_add],fun p _ => by rw [map_add,fx p,fy p,zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨by rw [map_neg,hx,neg_zero],fun p _ => by rw [map_neg,fx p,neg_zero]⟩

def ShaTwo (m : ℚ) : AddSubgroup (HOne m) where
  carrier := {x | x ∈ Sha m ∧ x+x=0}
  zero_mem' := ⟨(Sha m).zero_mem,zero_add _⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨(Sha m).add_mem hx hy,by rw [add_add_add_comm,fx,fy,zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨(Sha m).neg_mem hx,by rw [←neg_add,fx,neg_zero]⟩

theorem local_iff_vanish (K : Type) [Field K] [CharZero K] (z : Quad ℚ × Quad ℚ) :
    z ∈ localSub hm hl K ↔ resH (Rat.castHom K) m (kummerToH hm hl (Additive.ofMul z)) = 0 := by
  have h0 : (m:K)≠0 := Rat.cast_ne_zero.mpr hm
  have h1 : (m:K)≠1 := by exact_mod_cast hl
  rw [resH_kummer (Rat.castHom K) hm hl h0 h1,kummerToH_zero_iff]
  rfl

theorem in_selmer_iff (z : Quad ℚ × Quad ℚ) :
    z ∈ SelmerSub hm hl ↔ kummerToH hm hl (Additive.ofMul z) ∈ ShaTwo m := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨⟨(local_iff_vanish hm hl ℝ z).mp h,
      fun p _ => (local_iff_vanish hm hl ℚ_[p] z).mp (hp p)⟩,kummerToH_two hm hl z⟩
  rintro ⟨⟨h,hp⟩,_⟩
  exact ⟨(local_iff_vanish hm hl ℝ z).mpr h,
      fun p _ => (local_iff_vanish hm hl ℚ_[p] z).mpr (hp p)⟩

def obstruction : Additive (SelmerSub hm hl) →+ ShaTwo m where
  toFun z := ⟨kummerToH hm hl (Additive.ofMul z.toMul.val),
    (in_selmer_iff hm hl _).mp z.toMul.property⟩
  map_zero' := Subtype.ext (map_zero (kummerToH hm hl))
  map_add' z w := Subtype.ext (map_add (kummerToH hm hl)
    (Additive.ofMul z.toMul.val) (Additive.ofMul w.toMul.val))

theorem obstruction_val (z : SelmerSub hm hl) :
    (obstruction hm hl (Additive.ofMul z)).val = kummerToH hm hl (Additive.ofMul z.val) := rfl

theorem obstruction_surjective : Function.Surjective (obstruction hm hl) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,hz⟩ := recover_two_class hm hl x hx.2
  have hs : z ∈ SelmerSub hm hl := (in_selmer_iff hm hl z).mpr (hz.symm ▸ hx)
  exact ⟨Additive.ofMul (⟨z,hs⟩ : SelmerSub hm hl),Subtype.ext hz⟩

theorem obstruction_zero_iff (z : SelmerSub hm hl) :
    obstruction hm hl (Additive.ofMul z) = 0 ↔ z.val ∈ trivialSub hm hl := by
  rw [Subtype.ext_iff,obstruction_val]
  exact kummerToH_zero_iff hm hl z.val

def kernelEquiv : (obstruction hm hl).ker ≃ trivialSub hm hl where
  toFun z := ⟨z.val.toMul.val,(obstruction_zero_iff hm hl z.val.toMul).mp z.property⟩
  invFun z :=
    let w : SelmerSub hm hl := ⟨z.val,trivial_le_selmer hm hl z.property⟩
    ⟨Additive.ofMul w,(obstruction_zero_iff hm hl w).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact cardinal identity, with finite cardinality represented by Nat.card. -/
theorem selmer_card_eq :
    Nat.card (SelmerSub hm hl) = Nat.card (ShaTwo m) * Nat.card (trivialSub hm hl) := by
  have h := (obstruction hm hl).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
    (obstruction hm hl) (obstruction_surjective hm hl)).toEquiv,
    Nat.card_congr (kernelEquiv hm hl),Nat.card_congr Additive.toMul] at h
  exact h

theorem eight_card_eq (h : Nat.card (Classes m) = 8) :
    Nat.card (ShaTwo m) * Nat.card (trivialSub hm hl) = 8 :=
  (selmer_card_eq hm hl).symm.trans (selmer_eight hm hl h)

include hm hl in
theorem shaTwo_finite (h : Nat.card (Classes m) = 8) : Finite (ShaTwo m) := by
  have hfin := Nat.finite_of_card_ne_zero ((selmer_eight hm hl h).trans_ne (by decide))
  exact Finite.of_surjective _ (obstruction_surjective hm hl)

end Rational
end AstraSelmer
#print axioms AstraSelmer.obstruction_surjective
#print axioms AstraSelmer.kernelEquiv
#print axioms AstraSelmer.selmer_card_eq
#print axioms AstraSelmer.shaTwo_finite
