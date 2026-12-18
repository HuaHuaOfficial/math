import DotsRamSeparate

/-! The prime threshold here is *before* both the CM data and the
embedding.  Every root of the single monic auxiliary polynomial can
have a residue collision with at most one discriminant prime. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]

open Polynomial
private theorem room (a : K₂) :
    ∃ B : ℕ, ∀ p : ℕ, B<p → p.Prime → ∀ z : K₂, Fingerprint p z → 1≤‖z-a‖ := by
  by_cases h : ∃ q : ℕ, q.Prime ∧ ∃ w : K₂, Fingerprint q w ∧ ‖w-a‖<1
  · obtain ⟨q,hq,w,hf,hw⟩ := h
    refine ⟨q,?_⟩
    intro p hp h z hz
    by_contra! hl
    have he : ‖z-w‖<1 := by
      rw [show z-w=(z-a)-(w-a) by ring]
      exact (sub_norm_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hl hw)
    exact hp.ne' (separate h hq hz hf he)
  refine ⟨0,?_⟩
  intro p _ hp z hz
  by_contra! hl
  exact h ⟨p,hp,z,hz,hl⟩

private theorem sparse (s : Multiset K₂) :
    ∃ B : ℕ, ∀ p : ℕ, B<p → p.Prime → ∀ z : K₂, Fingerprint p z →
      1 ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by intros;simp⟩
  | @cons a s ih =>
    obtain ⟨B,h⟩ := ih
    obtain ⟨C,g⟩ := room a
    refine ⟨max B C,?_⟩
    intro p hp hq z hz
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact one_le_mul_of_one_le_of_one_le (g p ((le_max_right _ _).trans_lt hp) hq z hz)
      (h p ((le_max_left _ _).trans_lt hp) hq z hz)

theorem exclude (m : ℕ) (hm : 0 < m) :
    ∃ B : ℕ, ∀ p : ℕ, B<p → p.Prime → ∀ z : K₂, Fingerprint p z → 1≤‖z^m-1‖ := by
  let F : K₂[X] := X^m-C 1
  have hF : F.Monic := monic_X_pow_sub_C _ hm.ne'
  obtain ⟨B,h⟩ := sparse F.roots
  refine ⟨B,?_⟩
  intro p hp hq z hz
  have hh := h p hp hq z hz
  rw [← (IsAlgClosed.splits F).eval_eq_prod_roots_of_monic hF z] at hh
  simpa only [F,eval_sub,eval_pow,eval_X,eval_C] using hh

/-- Test modulus from the reduction of P, not from any CM sample. -/
theorem modulus {P:ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : K₂, ‖z‖=1 →
      ‖P.eval₂ (Int.castRingHom K₂) z‖<1 → ‖z^m-1‖<1 := by
  obtain ⟨a,r,hr,Q,R,he⟩ := AxisPair.Drift.cycle hP
  have hab : 2^a < (2:ℕ)^(a+r) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨2^(a+r)-2^a,Nat.sub_pos_of_lt hab,?_⟩
  intro z hz h
  let c := max (1/2:ℝ) ‖P.eval₂ (Int.castRingHom K₂) z‖
  have hc : c < 1 := max_lt (by norm_num) h
  have hh : ‖z^(2^a)-z^(2^(a+r))‖≤c := by
    by_contra! ht
    exact (le_max_right _ _).not_gt (AxisPair.Drift.test he hz (le_max_left _ _) ht)
  have e : z^(2^a)-z^(2^(a+r))=z^(2^a)*(1-z^(2^(a+r)-2^a)) := by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hab.le]
  rw [e,norm_mul,norm_pow,hz,one_pow,one_mul,norm_sub_rev] at hh
  exact hh.trans_lt hc

/-- For a nonzero P mod 2 (not necessarily monic), there is a threshold
for every CM horizontal orbit at once. -/
theorem uniform {P:ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    ∃ B : ℕ, ∀ p : ℕ, B<p → p.Prime → ∀ z : K₂, Fingerprint p z →
      ‖P.eval₂ (Int.castRingHom K₂) z‖=1 := by
  obtain ⟨m,hm,g⟩ := modulus hP
  obtain ⟨B,h⟩ := exclude m hm
  refine ⟨B,?_⟩
  intro p hp hq z hz
  have hv : ‖z‖=1 := by
    obtain ⟨_,x,_,rfl,hx,_⟩ := hz
    exact hx 0
  exact le_antisymm (AxisPair.Drift.integral P hv)
    (le_of_not_gt (fun ht => (h p hp hq z hz).not_gt (g z hv ht)))

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.exclude
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.modulus
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.uniform
