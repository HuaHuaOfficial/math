import DotsCrossGrid
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.Option

/-! Fixed-class preprocessing for the homogeneous selection problem.
There is only one new pair of residues and there is no change to the real
domain or to any old price. Neither coordinates nor a positive arity
are needed: even at arity zero the homogeneous quadratic detects (0,0).
-/
namespace DotsLift.CrossPrime
open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k L : ℕ} {F D : Frame k} {x y : ℤ}

theorem Admissible.G_pos (h : Admissible D) (j : Slot k) : 0 < G D j := by
  unfold G
  exact Finset.prod_pos fun p hp => pow_pos ((h.support p).mp hp).1.pos _

/-- Exact valuations in the entire fixed class, not only at a centre. -/
theorem Admissible.split_value (h : Admissible D) (hc : InClass D x y) (j : Slot k) :
    ∃ z : ℤ, V D.forms x y j = (G D j : ℤ) * z ∧ Nat.Coprime D.modulus z.natAbs := by
  have hd : (G D j : ℤ) ∣ V D.forms x y j := by
    rw [G,Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hn
      exact (Nat.coprime_pow_primes (D.powers p j) (D.powers q j)
        ((h.support p).mp hp).1 ((h.support q).mp hq).1 hn).isCoprime
    · intro p hp
      rw [Nat.cast_pow]
      exact (h.fixed x y hc p hp j).1
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,hz,Nat.coprime_of_dvd ?_⟩
  intro p hp ht hv
  have hs := (h.support p).mpr ⟨hp,ht⟩
  have hg : p ^ D.powers p j ∣ G D j :=
    Finset.dvd_prod_of_mem (fun i => i ^ D.powers i j) hs
  have hi : (p:ℤ) ^ D.powers p j ∣ (G D j : ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr hg
  apply (h.fixed x y hc p hs j).2
  rw [hz,pow_succ]
  exact mul_dvd_mul hi (Int.natCast_dvd.mpr hv)

/-- A refinement can forget the extra modulus after the *same* joint sample. -/
structure Refinement (F D : Frame k) : Prop where
  forms : F.forms = D.forms
  u₀ : F.u₀ = D.u₀
  u₁ : F.u₁ = D.u₁
  v₀ : F.v₀ = D.v₀
  v₁ : F.v₁ = D.v₁
  support : D.S ⊆ F.S
  congr : ∀ x y, InClass F x y → InClass D x y
  costs : G F = G D

theorem Refinement.pull (h : Refinement F D) (he : E F) : E D := by
  intro n
  obtain ⟨B,r,s,q,hq⟩ := he n
  refine ⟨B,r,s,q,hq.scale,h.congr r s hq.congr,?_,?_,hq.distinct,hq.prime,?_,?_⟩
  · rw [← h.u₀,← h.u₁]
    exact hq.first
  · rw [← h.v₀,← h.v₁]
    exact hq.second
  · exact fun j => ⟨fun hj => (hq.fresh j).1 (h.support hj),(hq.fresh j).2⟩
  · rw [← h.forms,← h.costs]
    exact hq.value

private theorem promote_axis {M : ℕ} (h : Admissible D) (hM : M ≠ 0)
    (hd : D.modulus ∣ M) (f : ℕ → ℤ)
    (hf : ∀ p ∈ M.primeFactors, p ∈ D.S → f p = y)
    (hx : ∀ p ∈ M.primeFactors, x ≡ f p [ZMOD powerAt M p]) :
    y ≡ x [ZMOD D.modulus] := by
  apply local_to_mod hM (Int.natCast_dvd_natCast.mpr hd)
  intro p hp ht
  have hs := (h.support p).mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,Int.natCast_dvd_natCast.mp ht⟩
  rw [← hf p hp hs]
  exact (hx p hp).symm

/-- Enlarge an arbitrary admissible fixed modulus by an arbitrary positive
integer. On new primes all valuations are zero. On old primes no
cancellation or alteration of the chosen valuations takes place. -/
theorem Admissible.widen (h : Admissible D) (hL : 0 < L) :
    ∃ F : Frame k, F.modulus = D.modulus * L ∧ Admissible F ∧ Refinement F D := by
  let M := D.modulus * L
  have hm : 0 < M := Nat.mul_pos h.modulus hL
  have hd : D.modulus ∣ M := dvd_mul_right _ _
  have hdi := Int.natCast_dvd_natCast.mpr hd
  have hs : D.S ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨hp',ht⟩ := (h.support p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',ht.trans hd,hm.ne'⟩
  have hw : ∀ p ∈ M.primeFactors, ∃ u v : ℤ,
      (p ∈ D.S → u = D.r₀ ∧ v = D.s₀) ∧
      (p ∉ D.S → ∀ j, ¬ (p:ℤ) ∣ V D.forms u v j) := by
    intro p hp
    by_cases ht : p ∈ D.S
    · exact ⟨D.r₀,D.s₀,fun _ => ⟨rfl,rfl⟩,fun hn => (hn ht).elim⟩
    · obtain ⟨u,v,hv⟩ := h.outside p (Nat.mem_primeFactors.mp hp).1 ht
      exact ⟨u,v,fun hh => (ht hh).elim,fun _ => hv⟩
  choose! f g hfg using hw
  obtain ⟨r,hr⟩ := gridCRT M f
  obtain ⟨s,hv⟩ := gridCRT M g
  have h₁ : D.r₀ ≡ r [ZMOD D.modulus] :=
    promote_axis h hm.ne' hd f (fun p hp hx => ((hfg p hp).1 hx).1) hr
  have h₂ : D.s₀ ≡ s [ZMOD D.modulus] :=
    promote_axis h hm.ne' hd g (fun p hp hx => ((hfg p hp).1 hx).2) hv
  let F : Frame k := {D with
    modulus := M
    r₀ := r
    s₀ := s
    S := M.primeFactors
    powers := fun p j => if p ∈ D.S then D.powers p j else 0}
  have hback : ∀ x y, InClass F x y → InClass D x y := by
    intro x y hxy
    have h₃ : r ≡ x [ZMOD M] := Int.modEq_iff_dvd.mpr hxy.1
    have h₄ : s ≡ y [ZMOD M] := Int.modEq_iff_dvd.mpr hxy.2
    exact ⟨(h₁.trans (h₃.of_dvd hdi)).dvd,(h₂.trans (h₄.of_dvd hdi)).dvd⟩
  have hnew : ∀ p ∈ M.primeFactors, p ∉ D.S →
      ∀ x y, InClass F x y → ∀ j, ¬ (p:ℤ) ∣ V D.forms x y j := by
    intro p hp hn x y hxy j hu
    have hpi := Int.natCast_dvd_natCast.mpr (Nat.mem_primeFactors.mp hp).2.1
    have hx : r ≡ x [ZMOD M] := Int.modEq_iff_dvd.mpr hxy.1
    have hy : s ≡ y [ZMOD M] := Int.modEq_iff_dvd.mpr hxy.2
    exact (hfg p hp).2 hn j ((V_modEq D.forms
      ((hx.symm.of_dvd hpi).trans (at_mod hp (hr p hp)))
      ((hy.symm.of_dvd hpi).trans (at_mod hp (hv p hp))) j).dvd_iff.mp hu)
  refine ⟨F,rfl,⟨h.regular,h.area,h.closure,hm,?_,?_,?_,?_⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,hs,hback,?_⟩⟩
  · exact fun _ => Nat.mem_primeFactors_of_ne_zero hm.ne'
  · intro p hp ht
    by_cases ho : p ∈ D.S
    · have hpi := Int.natCast_dvd_natCast.mpr ((h.support p).mp ho).2
      exact h.primitive p ho ⟨(h₁.of_dvd hpi).dvd_iff.mpr ht.1,
        (h₂.of_dvd hpi).dvd_iff.mpr ht.2⟩
    · have hc : InClass F r s := by simp [InClass,F]
      apply hnew p hp ho r s hc none
      have hx : r ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr ht.1
      have hy : s ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr ht.2
      exact (V_modEq D.forms hx hy none).dvd_iff.mpr (by simp [V])
  · intro x y hxy p hp j
    by_cases ho : p ∈ D.S
    · simpa only [F,if_pos ho] using h.fixed x y (hback x y hxy) p ho j
    · simpa only [F,if_neg ho,ExactAt,pow_zero,one_dvd,zero_add,pow_one,true_and]
        using hnew p hp ho x y hxy j
  · exact fun p hp hn => h.outside p hp (fun ht => hn (hs ht))
  · funext j
    unfold G
    refine (Finset.prod_subset (show D.S ⊆ F.S from hs) ?_).symm.trans ?_
    · intro p _ hn
      simp [F,hn]
    · exact Finset.prod_congr rfl (fun p hp => by simp [F,hp])

theorem Admissible.split_congr (h : Admissible D)
    (hd : ∀ j, G D j * L ∣ D.modulus) (j : Slot k) :
    ∃ c : ℤ, Nat.Coprime L c.natAbs ∧
      ∀ x y, InClass D x y → ∃ z : ℤ,
        V D.forms x y j = (G D j : ℤ) * z ∧ c ≡ z [ZMOD L] ∧
        Nat.Coprime D.modulus z.natAbs := by
  obtain ⟨c,hc,hc'⟩ := h.split_value (x:=D.r₀) (y:=D.s₀) (by simp [InClass]) j
  have hi : (G D j : ℤ)*(L:ℤ) ∣ (D.modulus:ℤ) := by
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr (hd j)
  refine ⟨c,hc'.of_dvd_left ((dvd_mul_left _ _).trans (hd j)),?_⟩
  intro x y hxy
  obtain ⟨z,hz,hu⟩ := h.split_value hxy j
  refine ⟨z,hz,?_,hu⟩
  have hg : (G D j : ℤ) ≠ 0 := by exact_mod_cast (h.G_pos j).ne'
  apply Int.ModEq.mul_left_cancel' hg
  rw [← hc,← hz]
  exact (V_modEq D.forms (Int.modEq_iff_dvd.mpr hxy.1)
    (Int.modEq_iff_dvd.mpr hxy.2) j).of_dvd hi

/-- A fixed modulus large enough for all divided forms simultaneously.
Callers may include any sequence of positive norm, lattice, discriminant
or small-prime factors in L; no coprimality hypothesis on L is needed. -/
theorem Admissible.prepare (h : Admissible D) (hL : 0 < L) :
    ∃ F : Frame k, Admissible F ∧ Refinement F D ∧
      D.modulus ∣ F.modulus ∧ L ∣ F.modulus ∧
      ∀ j, G F j * L ∣ F.modulus := by
  have hp : 0 < ∏ i : Slot k, G D i := Finset.prod_pos (fun i _ => h.G_pos i)
  obtain ⟨F,hF,h₀,h₁⟩ := h.widen (Nat.mul_pos hp hL)
  refine ⟨F,h₀,h₁,?_,?_,?_⟩
  · rw [hF]; exact dvd_mul_right _ _
  · rw [hF]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro j
    rw [hF,h₁.costs]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (Finset.dvd_prod_of_mem (G D) (Finset.mem_univ j)) (dvd_refl L)) _

/-- The admissibility step does not introduce a new selection hypothesis. -/
theorem narrow_of_prepared
    (f : Frame k → ℕ) (hf : ∀ D, Admissible D → 0 < f D)
    (hsel : ∀ D F : Frame k, Coordinates F.forms → Admissible F →
      Refinement F D → D.modulus ∣ F.modulus → f D ∣ F.modulus →
      (∀ j, G F j * f D ∣ F.modulus) → E F) :
    NarrowSelection k := by
  intro D hc h
  obtain ⟨F,hF,h₁,hd,hL,hg⟩ := h.prepare (hf D h)
  exact h₁.pull (hsel D F (by rw [h₁.forms]; exact hc) hF h₁ hd hL hg)

#print axioms Admissible.split_value
#print axioms Refinement.pull
#print axioms Admissible.widen
#print axioms Admissible.split_congr
#print axioms Admissible.prepare
#print axioms narrow_of_prepared
end DotsLift.CrossPrime
