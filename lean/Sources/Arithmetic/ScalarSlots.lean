import AstraOrderBits
import AstraScalarValuation

/-!
# Localization on squareclasses and generation of the three dyadic bits
-/
noncomputable section
namespace AstraScalar
open AstraHilbert
variable {K L : Type*} [Field K] [Field L]

def classPush (f : K →+* L) : Classes K →* Classes L :=
  QuotientGroup.map (Squares K) (Squares L) (Units.map f.toMonoidHom) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map f.toMonoidHom x,(map_pow _ _ (2:ℕ)).symm⟩)

theorem classPush_mk (f : K →+* L) (x : Kˣ) :
    classPush f (classMap K x)=classMap L (Units.map f.toMonoidHom x) := rfl

def bitMap : Classes ℚ_[2] →* Slots :=
  QuotientGroup.lift (Squares ℚ_[2]) bits (by
    rintro _ ⟨x,rfl⟩
    exact (bits_ker _).mpr ⟨(x:ℚ_[2]),by rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq]⟩)

theorem bitMap_mk (x : ℚ_[2]ˣ) :
    bitMap (classMap ℚ_[2] x)=slot (ord (x:ℚ_[2])) (eps (x:ℚ_[2])) (omg (x:ℚ_[2])) := rfl

theorem bitMap_injective : Function.Injective bitMap := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Squares ℚ_[2]) x
  obtain ⟨r,hr⟩ := (bits_ker u).mp hx
  have hn : r≠0 := by intro he;apply u.ne_zero;rw [hr,he,mul_zero]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 r hn,?_⟩
  apply Units.ext
  rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq]
  exact hr.symm

theorem slots_card : Nat.card Slots=8 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem slots_generate {G : Type*} [Group G] (f : G →* Slots)
    (x y z : G) (e : ZMod 2) (hx : f x=slot 1 0 0) (hy : f y=slot 0 1 0)
    (hz : f z=slot 0 e 1) : Function.Surjective f := by
  intro t
  obtain ⟨a,b,c,h⟩ : ∃ a b c : ZMod 2, t=slot a b c :=
    ⟨t.toAdd.1,t.toAdd.2.1,t.toAdd.2.2,rfl⟩
  have he : ∀ i j k l : ZMod 2,
      slot 1 0 0 ^ i.val * slot 0 1 0 ^ (j-l*k).val * slot 0 l 1 ^ k.val=slot i j k := by
    decide
  refine ⟨x^a.val*y^(b-e*c).val*z^c.val,?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,hx,hy,hz,he,h]

end AstraScalar
#print axioms AstraScalar.classPush
#print axioms AstraScalar.bitMap_injective
#print axioms AstraScalar.slots_generate
