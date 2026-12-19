import ReciprocalSums.Descent.CM
import ReciprocalSums.Descent.Product
import ReciprocalSums.Descent.Limit

/-! selected, the genuine analytic class product and its residual unit are
simultaneous. The center here belongs to the Eisenstein ratio BEFORE
any odd Euler depletions, not the sought nonzero point of the curve. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {p N q K T : ℕ} {ε m : ℚ} {χ : Quad ℚ}
variable {L : Type} [Field L] [NumberField L] [Fact p.Prime] [Fact q.Prime]

structure WithEis (L : Type) [Field L] [NumberField L] (p N q : ℕ)
    [Fact p.Prime] [Fact q.Prime] extends Realized L p N q where
  S : DyadicAt p πN
  even : 2 ∣ N
  source₂ : ∀ c n, level (S.projection n) (S.quotientIdeal (R.rep c).val n).toAddSubgroup =
    scale ((2:𝓞 L)^n) (R.rep c).val.toAddSubgroup
  exact₂ : ∀ c n, Nonempty (ZMod (2^n) ≃+
    (Pull.isogeny (S.projection n) o (S.quotientIdeal (R.rep c).val n).toAddSubgroup).ker)
  products : ∀ n : ℕ, (∏ c, S.ratio o (R.rep c).val n) = (((o.i S.y)^12)⁻¹)^n
  eis_product : (∏ c, S.eis o (R.rep c).val) = o.i (S.y^12)
  integral : ∃! z, S.EisCenter o R z ∧ IsUnit z
  log_limit : Tendsto (fun n : ℕ => (((S.e (S.y^12):ℚ_[2])^(2^n)-1)/(48*2^n)))
    atTop (𝓝 (S.L:ℚ_[2]))
  center_ne : S.EisCenter o R (-S.L) ∧ IsUnit (-S.L)

theorem augment (c : CompanionData T m p χ) (hp7 : 7 < p) (hd : 2 ∣ N) :
    letI := cut_number_field c.2.2.2.2.1
    ∀ X : Realized (cutField χ) p N q,
      ∃ Y : WithEis (cutField χ) p N q, Y.toRealized = X := by
  let := cut_number_field c.2.2.2.2.1
  let := quadratic_order (cut_degree c.2.2.2.2.1)
  intro X
  have hm := c.2.1
  obtain ⟨x,hx⟩ := cut_root c.2.2.2.2.1
  obtain ⟨r,ω,_,hr,hw⟩ := integral_pair (by omega : p%4=3) hx
  obtain ⟨S⟩ := realize_two hm hp7 hr hw X.πN hd
  have hu := (cut_arithmetic (Fact.out : p.Prime) (by omega) c.2.2.2.2.1).2
  refine ⟨⟨X,S,hd,(fun a n => S.quotient_level (X.R.hN a) hd (by omega) n),
    (fun a n => S.exact_quotient X.o (X.R.hN a) hd n),S.all_products X.o X.R hu,
    S.eis_product X.o X.R hu,S.unit_center X.o X.R hu,?_,
    ⟨⟨S.y^12,S.eis_product X.o X.R hu,?_⟩,S.unit.neg⟩⟩,rfl⟩
  · simpa only [map_pow] using S.log.limit
  · rw [map_pow,neg_neg];exact S.log

theorem sample_eis (s : Sample K ε m) (T : ℕ)
    (hN : 0 < N) (hd : 2 ∣ N) (h₂ : q ≠ 2) (hn : q.Coprime N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ)
      (c : CompanionData (T+q+4*N) m p χ),
      letI := cut_number_field c.2.2.2.2.1
      Nonempty (WithEis (cutField χ) p N q) := by
  obtain ⟨p,hp,χ,c,h⟩ := sample_trace s T hN h₂ hn
  let := cut_number_field c.2.2.2.2.1
  obtain ⟨X⟩ := h
  obtain ⟨Y,_⟩ := augment c (by have := c.1;omega) hd X
  exact ⟨p,hp,χ,c,⟨Y⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM
