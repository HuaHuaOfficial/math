import ReceiverBottomNorm

/-! Reindexing through the true horizontal prime. The central value
remains exactly the dyadic unit computed for the original orbit. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)

theorem eis_class {I J : (Ideal A)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    S.eis o I.val = S.eis o J.val := by
  obtain ⟨x,y,hx,hy,hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hn (x : A) (hx : x ≠ 0) : o.i x ≠ 0 := fun ht => hx (o.inj (ht.trans (map_zero _).symm))
  have hw (n : ℕ) :
      S.VDelta o I.val n = S.VDelta o J.val n * ((o.i x)^12/(o.i y)^12) := by
    rw [S.v_normal,S.v_normal,← scale_D o x hx (S.quotientIdeal I.val n),← scale_D o y hy (S.quotientIdeal J.val n)]
    rw [DyadicAt.quotientIdeal,DyadicAt.quotientIdeal,← mul_assoc (span {x}),
      ← mul_assoc (span {y}),hxy]
    have := hn y hy
    field_simp
  rw [DyadicAt.eis,DyadicAt.eis,hw,hw,hw]
  let z := (o.i x)^12/(o.i y)^12
  have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ (hn x hx)) (pow_ne_zero _ (hn y hy))
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_succ]
  exact mul_div_mul_right _ _ (pow_ne_zero 3 hz)

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

set_option maxHeartbeats 900000 in
theorem disk_centers (B : Reps A N q) (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1) :
    (∏ c, S.eis o ((B.rep c).val * dyadic S.ω)) = o.i (S.y^12) := by
  let σ := Equiv.mulRight (ClassGroup.mk0 (Dyadic.prime S.ω))
  have hh (c) : ClassGroup.mk0 (B.rep c*Dyadic.prime S.ω) = ClassGroup.mk0 (B.rep (σ c)) := by
    rw [map_mul,B.at_class,B.at_class];rfl
  rw [← S.eis_product o B hu,← Equiv.prod_comp σ (fun c => S.eis o (B.rep c).val)]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  exact eis_class S o (I := B.rep c*Dyadic.prime S.ω) (J := B.rep (σ c)) (hh c)

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.eis_class
#print axioms DotsCurve.Center.Receiver.CM.Tate.disk_centers