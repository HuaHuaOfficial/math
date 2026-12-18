import DotsQuadraticData

/-! The old CM datum, without any choice of an elliptic-curve point.
For one and the same CP140 prime, all finite levels supported on its tested
split primes admit primitive discriminant -p orientations. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer
open scoped Classical

variable {K N p T : ℕ} {ε m : ℚ} {χ : Quad ℚ}

theorem integral_root {q : ℕ} [Fact q.Prime] (a : ℕ)
    (h : IsSquare (-(p : ℚ_[q]))) : IsSquare (-(p : ZMod (q^a))) := by
  obtain ⟨x,hx⟩ := h
  have hn : ‖(p : ℚ_[q])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=q) (p : ℤ)
  have hnn := congrArg norm hx
  rw [norm_neg,norm_mul] at hnn
  let u : ℤ_[q] := x.lift (by nlinarith)
  have hu : -(p : ℤ_[q]) = u*u := by apply PadicInt.ext; exact hx
  exact ⟨PadicInt.toZModPow a u, by
    simpa using congrArg (PadicInt.toZModPow a) hu⟩

/-- A predicate on the prime support, not a size bound on the exponents. -/
def Tested (T N : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ N → q ≤ T

theorem simultaneous [Fact p.Prime] (c : CompanionData T m p χ) (n : ℕ)
    (hn : 0 < n) (ht : Tested T n) : IsSquare (-(p : ZMod n)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,Subsingleton.elim _ _⟩
  | prime_pow q a hq ha =>
    letI : Fact q.Prime := ⟨hq⟩
    exact integral_root a (c.2.2.2.1 q (ht _ hq (dvd_pow_self _ ha.ne')))
  | coprime a b ha hb h ih jh =>
    obtain ⟨x,hx⟩ := ih (by omega) (fun q hq hd => ht _ hq (dvd_mul_of_dvd_left hd _))
    obtain ⟨y,hy⟩ := jh (by omega) (fun q hq hd => ht _ hq (dvd_mul_of_dvd_right hd _))
    let e := ZMod.chineseRemainder h
    refine ⟨e.symm (x,y),e.injective ?_⟩
    rw [map_neg,map_natCast,map_mul,RingEquiv.apply_symm_apply]
    exact Prod.ext hx hy

structure Form (p N : ℕ) where
  b : ℕ
  c : ℕ
  level : 0 < N
  discr : b^2 + p = 4*N*c
  primitive : b.Coprime N

theorem orientation [hp : Fact p.Prime] (c : CompanionData T m p χ)
    (hN : 0 < N) (ht : Tested T (4*N)) : Nonempty (Form p N) := by
  have hn : 0 < 4*N := by positivity
  letI : NeZero (4*N) := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := simultaneous c _ hn ht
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
  exact (ne_of_lt ((ht _ hq hq').trans_lt c.1)) he

theorem sample_form (s : Sample K ε m) (hN : 0 < N) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ),
      CompanionData (T+4*N) m p χ ∧ Nonempty (Form p N) := by
  obtain ⟨p,hp,χ,c⟩ := actual_quadratic_data s (T+4*N)
  exact ⟨p,hp,χ,c,orientation c hN fun _ _ hd =>
    (Nat.le_of_dvd (by positivity) hd).trans (Nat.le_add_left _ _)⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.integral_root
#print axioms DotsCurve.Center.Receiver.CM.simultaneous
#print axioms DotsCurve.Center.Receiver.CM.orientation
#print axioms DotsCurve.Center.Receiver.CM.sample_form