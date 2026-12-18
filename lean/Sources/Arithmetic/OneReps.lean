import AstraOneUnits

/-! An irreducible divisor contributes a square class independent of every
unit, even if the ring of integers has nontrivial class group. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField NumberField.Units
open scoped Classical
variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem integral_square {x : 𝓞 L} (h : IsSquare (x:L)) : IsSquare x := by
  obtain ⟨y,hy⟩ := h
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [sq,←hy]
    exact x.property)
  exact ⟨⟨y,hi⟩,Subtype.ext hy⟩

omit [NumberField L] in
theorem irred_separate {x : 𝓞 L} (hx : Irreducible x)
    (u : (𝓞 L)ˣ) : ¬IsSquare (↑(u.val * x) : L) := by
  intro h
  obtain ⟨z,hz⟩ := integral_square h
  have hd : z*z ∣ x := by
    rw [←hz]
    exact ⟨↑(u⁻¹),by rw [mul_right_comm,Units.mul_inv,one_mul]⟩
  have hu := hx.isUnit_of_mul_self_dvd hd
  have hs : IsUnit (u.val*x) := hz.symm ▸ hu.mul hu
  exact hx.not_isUnit (isUnit_of_mul_isUnit_right hs)

theorem separate_unit_in_field {t : torsion L} (ht : ∀ u : torsion L, t ≠ u*u)
    (e f : Bits L) (h : IsSquare (↑(unitRep t e * unitRep t f).val : L)) :
    e=f := by
  obtain ⟨z,hz⟩ := integral_square h
  exact unit_separate_ring ht e f z hz

def rep (t : torsion L) (x : 𝓞 L) (e : Bool × Bits L) : 𝓞 L :=
  (unitRep t e.2).val * (if e.1 then x else 1)

theorem separate {x : 𝓞 L} (hx : Irreducible x) {t : torsion L}
    (ht : ∀ u : torsion L, t ≠ u*u)
    (e f : Bool × Bits L) (h : IsSquare (↑(rep t x e * rep t x f) : L)) : e=f := by
  obtain ⟨a,e⟩ := e
  obtain ⟨b,f⟩ := f
  cases a <;> cases b <;> simp only [rep,Bool.false_eq_true,↓reduceIte,mul_one] at h
  · exact Prod.ext rfl (separate_unit_in_field ht e f h)
  · rw [←mul_assoc] at h
    exact False.elim (irred_separate hx (unitRep t e * unitRep t f) h)
  · rw [mul_right_comm] at h
    exact False.elim (irred_separate hx (unitRep t e * unitRep t f) h)
  apply congrArg (Prod.mk true)
  apply separate_unit_in_field ht
  rw [mul_mul_mul_comm] at h
  obtain ⟨z,hz⟩ := h
  have hx' : (x:L)≠0 := fun h => hx.ne_zero (Subtype.ext h)
  refine ⟨z/(x:L),?_⟩
  change (↑(unitRep t e).val : L) * ↑(unitRep t f).val * ((x:L)*x)=z*z at hz
  change (↑(unitRep t e).val : L) * ↑(unitRep t f).val = _
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hx' hx')]
  exact hz

theorem rep_dvd (t : torsion L) (x : 𝓞 L) (e : Bool × Bits L) :
    rep t x e ∣ x := by
  unfold rep
  split
  · exact ⟨↑((unitRep t e.2)⁻¹),by rw [mul_right_comm,Units.mul_inv,one_mul]⟩
  rw [mul_one]
  exact (unitRep t e.2).isUnit.dvd

theorem separate_divisors {a : 𝓞 L} (ha : ¬IsUnit a) (ha' : a ≠ 0) :
    ∃ F : Bool × Bits L → 𝓞 L, (∀ i, F i ∣ a) ∧
      ∀ i j, IsSquare (↑(F i * F j) : L) → i=j := by
  obtain ⟨t,ht⟩ := missing_torsion L
  obtain ⟨x,hx,hd⟩ := WfDvdMonoid.exists_irreducible_factor ha ha'
  exact ⟨rep t x,fun i => (rep_dvd t x i).trans hd,separate hx ht⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.separate_divisors

