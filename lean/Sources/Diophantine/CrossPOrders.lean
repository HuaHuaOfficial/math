import DotsCrossFaces
import ReceiverEis

/-! The CM orientation, both distinct cycles and the Eisenstein unit
require only the stated local squares on one chosen prime. No change
to a Legendre twist, and no old companion theorem or sample. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace DotsLift.CrossPrime.CleanTwist
open AstraSelmer (Quad Cuts)
open AstraQuadraticOrder NumberField
open DotsCurve.Center (cutField)
open DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors

variable {p N q T : ℕ} {χ : Quad ℚ}

theorem simultaneous (c : CleanTwist T p) (n : ℕ)
    (hn : 0 < n) (ht : Tested T n) : IsSquare (-(p : ZMod n)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,Subsingleton.elim _ _⟩
  | prime_pow q a hq ha =>
    letI : Fact q.Prime := ⟨hq⟩
    exact integral_root a (c.small q (ht _ hq (dvd_pow_self _ ha.ne')))
  | coprime a b ha hb h ih jh =>
    obtain ⟨x,hx⟩ := ih (by omega) (fun q hq hd => ht _ hq (dvd_mul_of_dvd_left hd _))
    obtain ⟨y,hy⟩ := jh (by omega) (fun q hq hd => ht _ hq (dvd_mul_of_dvd_right hd _))
    let e := ZMod.chineseRemainder h
    refine ⟨e.symm (x,y),e.injective ?_⟩
    rw [map_neg,map_natCast,map_mul,RingEquiv.apply_symm_apply]
    exact Prod.ext hx hy

theorem orientation [hp : Fact p.Prime] (c : CleanTwist T p)
    (hN : 0 < N) (ht : Tested T (4*N)) : Nonempty (Form p N) := by
  have hn : 0 < 4*N := by positivity
  letI : NeZero (4*N) := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := c.simultaneous _ hn ht
  obtain ⟨k,hk⟩ : 4*N ∣ x.val^2 + p := by
    apply (CharP.cast_eq_zero_iff (ZMod (4*N)) (4*N) _).mp
    rw [Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,sq,← hx,neg_add_cancel]
  refine ⟨⟨x.val,k,hN,hk,?_⟩⟩
  apply Nat.coprime_of_dvd
  intro q hq h₁ h₂
  have hq' : q ∣ 4*N := dvd_mul_of_dvd_right h₂ 4
  have hd : q ∣ x.val^2 + p := hk.symm ▸ dvd_mul_of_dvd_left hq' k
  have he := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp
    ((Nat.dvd_add_right (dvd_pow h₁ (by decide : (2:ℕ) ≠ 0))).mp hd)
  exact (ne_of_lt ((ht _ hq hq').trans_lt c.large)) he

theorem old_trace [hp : Fact p.Prime] [hq : Fact q.Prime]
    (c : CleanTwist T p) (hc : Cuts (-(p:ℚ)) χ) (hN : 0 < N) (ht : Tested T (4*N))
    (h₂ : q ≠ 2) (hT : q ≤ T) (hn : q.Coprime N) :
    letI := cut_number_field hc
    Nonempty (Realized (cutField χ) p N q) := by
  let := cut_number_field hc
  have hp' : p%8=7 := by have := c.residue;omega
  obtain ⟨ho,hu⟩ := cut_arithmetic hp.out hp' hc
  obtain ⟨f⟩ := c.orientation hN ht
  let := quadratic_order (cut_degree hc)
  obtain ⟨a,ha⟩ := cut_root hc
  obtain ⟨r,w,_,hr,hw⟩ := integral_pair (by omega : p%4=3) ha
  obtain ⟨o⟩ := oriented_exists f (by omega) hr hw
  obtain ⟨πN,_,_,hπN⟩ := o.level_projection
  obtain ⟨e⟩ := split_aux o h₂ (ne_of_lt (hT.trans_lt c.large))
    (c.simultaneous _ hq.out.pos fun _ _ hd => (Nat.le_of_dvd hq.out.pos hd).trans hT)
  obtain ⟨R⟩ := reps_exist (A := 𝓞 (cutField χ)) hN hq.out.pos
  refine ⟨⟨f,o,πN,hπN,R,e,ho,old_inj πN o R,desc_inj πN o R e hu,
    old_new_disjoint πN o R e,fun z => exact_level πN o (cover_old πN (R.hN z)),
    fun z d => exact_level πN o (e.cover_neighbour πN (R.hN z) hn d),
    fun z d => conductor_q o e (R.hq z) d,?_,orbit_formula πN o R e formalCycle hn⟩⟩
  intro z d
  rw [e.same_line]
  exact conductor_q o e (level_clean πN (R.hq z) hn) d

variable [Fact p.Prime] [Fact q.Prime]
theorem augment (c : CleanTwist T p) (hc : Cuts (-(p:ℚ)) χ) (hp7 : 7 < p) (hd : 2 ∣ N) :
    letI := cut_number_field hc
    ∀ X : Realized (cutField χ) p N q,
      ∃ Y : WithEis (cutField χ) p N q, Y.toRealized = X := by
  let := cut_number_field hc
  let := quadratic_order (cut_degree hc)
  intro X
  have hm := c.residue
  obtain ⟨x,hx⟩ := cut_root hc
  obtain ⟨r,ω,_,hr,hw⟩ := integral_pair (by omega : p%4=3) hx
  obtain ⟨S⟩ := realize_two hm hp7 hr hw X.πN hd
  have hu := (cut_arithmetic (Fact.out : p.Prime) (by omega) hc).2
  refine ⟨⟨X,S,hd,(fun a n => S.quotient_level (X.R.hN a) hd (by omega) n),
    (fun a n => S.exact_quotient X.o (X.R.hN a) hd n),S.all_products X.o X.R hu,
    S.eis_product X.o X.R hu,S.unit_center X.o X.R hu,?_,
    ⟨⟨S.y^12,S.eis_product X.o X.R hu,?_⟩,S.unit.neg⟩⟩,rfl⟩
  · simpa only [map_pow] using S.log.limit
  · rw [map_pow,neg_neg];exact S.log

theorem with_eis (c : CleanTwist T p) (hc : Cuts (-(p:ℚ)) χ)
    (hp7 : 7<p) (hN : 0<N) (h₀ : 2 ∣ N) (ht : 4*N ≤ T)
    (h₂ : q≠2) (hT : q≤T) (hn : q.Coprime N) :
    letI := cut_number_field hc
    Nonempty (WithEis (cutField χ) p N q) := by
  letI := cut_number_field hc
  obtain ⟨X⟩ := c.old_trace hc hN
    (fun _ _ hd => (Nat.le_of_dvd (by positivity) hd).trans ht) h₂ hT hn
  obtain ⟨Y,_⟩ := c.augment hc hp7 h₀ X
  exact ⟨Y⟩

#print axioms simultaneous
#print axioms orientation
#print axioms old_trace
#print axioms augment
#print axioms with_eis
end DotsLift.CrossPrime.CleanTwist