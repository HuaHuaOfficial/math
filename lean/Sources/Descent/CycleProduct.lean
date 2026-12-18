import ReceiverPairs

/-! Telescoping weight-12 products using actual ideals.
No analytic reciprocity or arithmetic specialization is used here. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] [IsDedekindDomain A] {p N q : ℕ} {f : Form p N}

omit [IsDedekindDomain A] in
theorem span_product {ι : Type} [Fintype ι] (b : ι → A) :
    Ideal.span {∏ c, b c} = ∏ c, Ideal.span {b c} := by
  let sp : A →* Ideal A := {
    toFun := fun x => Ideal.span {x}
    map_one' := by simp
    map_mul' := fun x y => (Ideal.span_singleton_mul_span_singleton x y).symm }
  exact map_prod sp b Finset.univ

variable [Fintype (ClassGroup A)]
theorem class_product (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1)
    (R : Reps A N q) (P : (Ideal A)⁰) (u : A)
    (hu' : P.val ^ Fintype.card (ClassGroup A) = Ideal.span {u})
    (E : ClassGroup A ≃ ClassGroup A)
    (a b : ClassGroup A → A)
    (h : ∀ c, Ideal.span {a c} * ((R.rep c).val * P.val) =
      Ideal.span {b c} * (R.rep (E c)).val) :
    (∏ c, b c)^12 = ((∏ c, a c)*u)^12 := by
  have he : (∏ c, Ideal.span {a c} * ((R.rep c).val * P.val)) =
      ∏ c, Ideal.span {b c} * (R.rep (E c)).val := Finset.prod_congr rfl (fun c _ => h c)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,hu',
    Equiv.prod_comp E (fun c => (R.rep c).val),← span_product,← span_product,
    mul_left_comm (Ideal.span {∏ c, a c})] at he
  have he' : Ideal.span {(∏ c, a c)*u} = Ideal.span {∏ c, b c} := by
    apply mul_right_cancel₀ (show (∏ c, (R.rep c).val) ≠ 0 from
      Finset.prod_ne_zero_iff.mpr fun c _ => mem_nonZeroDivisors_iff_ne_zero.mp
        (R.rep c).property)
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact (mul_comm _ _).trans he
  obtain ⟨w,hw⟩ := Ideal.span_singleton_eq_span_singleton.mp he'
  rw [← hw,mul_pow]
  rcases hu _ w.isUnit with h|h <;> rw [h] <;> ring

def lattice (o : Oriented A f) (I : Ideal A) : AddSubgroup ℂ :=
  I.toAddSubgroup.map o.i.toAddMonoidHom

theorem weight_product (o : Oriented A f) (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1)
    (R : Reps A N q) (P : (Ideal A)⁰) (u : A)
    (hu' : P.val ^ Fintype.card (ClassGroup A) = Ideal.span {u})
    (D : AddSubgroup ℂ → ℂ)
    (hD : ∀ z : ℂ, z ≠ 0 → ∀ L, D (scale z L) * z^12 = D L)
    (h0 : ∀ c, D (lattice o (R.rep c).val) ≠ 0) :
    (∏ c, D (lattice o ((R.rep c).val * P.val)) / D (lattice o (R.rep c).val)) =
    ((o.i u)^12)⁻¹ := by
  let E := Equiv.mulRight (ClassGroup.mk0 P)
  have hh (c : ClassGroup A) := ClassGroup.mk0_eq_mk0_iff.mp
    (show ClassGroup.mk0 (R.rep c * P) = ClassGroup.mk0 (R.rep (E c)) by
      rw [map_mul,R.at_class,R.at_class];rfl)
  choose a b ha hb he using hh
  have hm := class_product hu R P u hu' E a b he
  have nz (x : A) (hx : x ≠ 0) : o.i x ≠ 0 := fun h => hx (o.inj
    (h.trans (map_zero _).symm))
  have hr (c : ClassGroup A) :
      D (lattice o ((R.rep c).val * P.val)) =
        (o.i (a c))^12 / (o.i (b c))^12 * D (lattice o (R.rep (E c)).val) := by
    have hc : scale (o.i (a c)) (lattice o ((R.rep c).val * P.val)) =
        scale (o.i (b c)) (lattice o (R.rep (E c)).val) := by
      unfold lattice
      rw [scale_image,scale_image,scale_ideal,scale_ideal]
      exact congrArg (fun I : Ideal A => lattice o I) (he c)
    rw [← hD _ (nz _ (ha c)),hc]
    calc
      _ = (o.i (a c))^12 / (o.i (b c))^12 *
          (D (scale (o.i (b c)) (lattice o (R.rep (E c)).val)) * (o.i (b c))^12) := by
            have hnb := nz _ (hb c)
            field_simp
      _ = _ := by rw [hD _ (nz _ (hb c))]
  simp_rw [hr,div_eq_mul_inv]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_inv_distrib,Finset.prod_inv_distrib,Equiv.prod_comp E
      (fun c => D (lattice o (R.rep c).val)),mul_assoc _ (∏ c, D (lattice o (R.rep c).val)),
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun c _ => h0 c),mul_one,
    Finset.prod_pow,Finset.prod_pow,← map_prod,← map_prod,← map_pow o.i (∏ c, b c),hm,map_pow,
    map_mul,mul_pow,mul_inv_rev]
  have hn := pow_ne_zero 12 (nz (∏ c, a c) (Finset.prod_ne_zero_iff.mpr fun c _ => ha c))
  rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.class_product
#print axioms DotsCurve.Center.Receiver.CM.weight_product