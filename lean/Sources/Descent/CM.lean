import ReceiverDistinct

/-! A simultaneous old CM datum on the CP140 quadratic field.
This is an unconditional construction on every realized sample.
It is not a construction of a modular parametrization or of a point of J. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer AstraQuadraticOrder NumberField
open scoped Classical nonZeroDivisors

variable {p N q T K : ℕ} {χ : Quad ℚ} {m ε : ℚ}
variable {L : Type} [Field L] [NumberField L]

/-- Freely summing the actual homothety classes; evaluating on this
cycle does not presuppose a choice of modular parametrization. -/
def formalCycle (x : PairClass) : FreeAbelianGroup PairClass :=
  FreeAbelianGroup.of x

structure Realized (L : Type) [Field L] [NumberField L] (p N q : ℕ) [Fact q.Prime] where
  f : Form p N
  o : Oriented (𝓞 L) f
  πN : (𝓞 L) →+* ZMod N
  ker : ∀ x, πN x = 0 ↔ o.i x ∈ (f.lat N).range
  R : Reps (𝓞 L) N q
  e : Split (𝓞 L) q
  odd : Odd (classNumber L)
  old_distinct : Function.Injective (base πN o R)
  new_distinct : Function.Injective (descPoint πN o R e)
  disjoint : ∀ d c, descPoint πN o R e d ≠ base πN o R c
  exact_old : ∀ c, Nonempty (ZMod N ≃+ (isogeny πN o (R.rep c).val.toAddSubgroup).ker)
  exact_new : ∀ c d, Nonempty (ZMod N ≃+ (isogeny πN o (e.sublat (R.rep c).val d)).ker)
  target : ∀ c (t : (ZMod q)ˣ) z,
    Stable ((e.sublat (R.rep c).val (some t)).map o.i.toAddMonoidHom) z ↔
      ∃ a : ℤ, ∃ y ∈ (f.lat 1).range, z = (a : ℂ) + q*y
  source : ∀ c (t : (ZMod q)ˣ) z,
    Stable ((level πN (e.sublat (R.rep c).val (some t))).map o.i.toAddMonoidHom) z ↔
      ∃ a : ℤ, ∃ y ∈ (f.lat 1).range, z = (a : ℂ) + q*y
  cycle : (∑ c, hecke πN o e formalCycle (R.rep c).val (R.hq c)) =
    2 • oldTrace πN o R formalCycle + newTrace πN o R e formalCycle

theorem companion_trace [hp : Fact p.Prime] [hq : Fact q.Prime]
    (c : CompanionData T m p χ) (hN : 0 < N) (ht : Tested T (4*N))
    (h₂ : q ≠ 2) (hT : q ≤ T) (hn : q.Coprime N) :
    letI := cut_number_field c.2.2.2.2.1
    Nonempty (Realized (cutField χ) p N q) := by
  let := cut_number_field c.2.2.2.2.1
  have hp' : p%8=7 := by have := c.2.1;omega
  obtain ⟨ho,hu⟩ := cut_arithmetic hp.out hp' c.2.2.2.2.1
  obtain ⟨f⟩ := orientation c hN ht
  obtain ⟨o⟩ := actual_order f c
  obtain ⟨πN,_,_,hπN⟩ := o.level_projection
  obtain ⟨e⟩ := tested_aux o h₂ hT c
  obtain ⟨R⟩ := reps_exist (A := 𝓞 (cutField χ)) hN hq.out.pos
  refine ⟨⟨f,o,πN,hπN,R,e,ho,old_inj πN o R,desc_inj πN o R e hu,
    old_new_disjoint πN o R e,fun z => exact_level πN o (cover_old πN (R.hN z)),
    fun z d => exact_level πN o (e.cover_neighbour πN (R.hN z) hn d),
    fun z d => conductor_q o e (R.hq z) d,?_,orbit_formula πN o R e formalCycle hn⟩⟩
  intro z d
  rw [e.same_line]
  exact conductor_q o e (level_clean πN (R.hq z) hn) d

theorem sample_trace [Fact q.Prime] (s : Sample K ε m) (T : ℕ)
    (hN : 0 < N) (h₂ : q ≠ 2) (hn : q.Coprime N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ)
      (c : CompanionData (T+q+4*N) m p χ),
      letI := cut_number_field c.2.2.2.2.1
      Nonempty (Realized (cutField χ) p N q) := by
  obtain ⟨p,hp,χ,c⟩ := actual_quadratic_data s (T+q+4*N)
  exact ⟨p,hp,χ,c,companion_trace c hN (fun _ _ hd =>
    (Nat.le_of_dvd (by positivity) hd).trans (Nat.le_add_left _ _)) h₂ (by omega) hn⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.companion_trace
#print axioms DotsCurve.Center.Receiver.CM.sample_trace