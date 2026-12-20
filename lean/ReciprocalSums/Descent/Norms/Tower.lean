import ReciprocalSums.Descent.Norms.Diamond

/-! Simultaneous tame specialization. All orders here, not just the
squarefree ones: a repeated step uses the exact non-backtracking
divided difference at the preceding edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
open Polynomial Spoke
open scoped Classical
local notation "k" => ZMod 2
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n d : ℕ} {B : Type} [CommRing B]

theorem of_image {R : Type} [CommRing R] (f : R →+* T)
    (hf : Function.Injective f) (g : R →+* B) (h : ∀ a, a≠0 → IsUnit (g a)) :
    ∃ P : Port T B, P.src = f.range ∧ ∀ a, P.ties (f a) (g a) := by
  have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker g := by
    intro x hx
    have he : f x=0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    rw [hf (he.trans (map_zero _).symm)]
    exact zero_mem _
  let v := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hk⟩
  have hv (a : R) : v (f.rangeRestrict a)=g a := RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨f.range,v,?_⟩,rfl,fun a => ⟨f.rangeRestrict a,rfl,hv a⟩⟩
  intro x hx
  obtain ⟨a,rfl⟩ := f.rangeRestrict_surjective x
  rw [hv]
  exact h _ (fun ha => hx (ha ▸ map_zero _))

theorem old_edge (hd : d∣n) : one (r*d)∈old n r :=
  Subring.subset_closure ⟨d,hd,rfl⟩

theorem old_div (hd : d∣n) : one d∈old n 1 := by
  simpa only [one_mul] using old_edge (r:=1) hd

theorem old_le (n r : ℕ) : old n r≤old (r*n) 1 := by
  apply Subring.closure_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  exact old_div (mul_dvd_mul_left _ hd)

structure Path (n : ℕ) (ι : k →+* B) (Y : ℕ → B) : Prop where
  odd : Odd n
  generic : ∀ a : k[X], a≠0 → IsUnit (at₀ ι (Y n) a)
  edge : ∀ (r d : ℕ), r.Prime → d*r∣n → ∃ H, Equation r H ∧
    (modAt H ι (Y (d*r))).eval (Y d)=0 ∧
    (modAt H ι (Y d)).eval (Y (d*r))=0 ∧
    (d*r*r∣n → (cutting (modAt H ι (Y (d*r))) (Y (d*r*r))).eval (Y d)=0)

variable {ι : k →+* B} {Y : ℕ → B}

theorem Path.strip (h : Path (r*n) ι Y) : Path n ι (fun a => Y (r*a)) := by
  refine ⟨(Nat.odd_mul.mp h.odd).2,h.generic,?_⟩
  intro s d hs hd
  obtain ⟨H,e,hx,hy,hz⟩ := h.edge s (r*d) hs (by rw [mul_assoc];exact mul_dvd_mul_left _ hd)
  refine ⟨H,e,by simpa only [mul_assoc] using hx,by simpa only [mul_assoc] using hy,
    ?_⟩
  intro hd'
  have hq : r*d*s*s∣r*n := by simpa only [mul_assoc] using mul_dvd_mul_left r hd'
  simpa only [mul_assoc] using hz hq

def Caught (n : ℕ) (Y : ℕ → B) : Prop := ∃ P : Port T B,
  P.src≤old n 1 ∧ ∀ d : ℕ, d∣n → P.ties (one d) (Y d)

theorem lift_old (hr : r≠0) (hn : n≠0) (h : Caught n (fun a => Y (r*a))) :
    ∃ P : Port T B, P.src≤old n r ∧ ∀ d : ℕ, d∣n → P.ties (one (r*d)) (Y (r*d)) := by
  obtain ⟨Q,hQ,hte⟩ := h
  let f := clock r hr 1
  have hi : Function.Injective f := clock_inj hr one_ne_zero
  obtain ⟨P,hP,ht⟩ := of_image (f.comp Q.src.subtype) (hi.comp Subtype.val_injective) Q.send Q.unit
  have hc (d : ℕ) (hd : d∣n) : f (one d)=one (r*d) := by
    rw [show f=clock r hr 1 from rfl,one,one,seed_clock hr (ne_zero_of_dvd_ne_zero hn hd),
      one_pow,mul_one]
  have ho : old n 1 ≤ (old n r).comap f := by
    apply Subring.closure_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    change f (one (1*d))∈old n r
    rw [one_mul,hc _ hd]
    exact old_edge hd
  refine ⟨P,?_,?_⟩
  · rw [hP]
    rintro _ ⟨a,rfl⟩
    exact ho (hQ a.property)
  intro d hd
  obtain ⟨a,ha,hb⟩ := hte d hd
  have hg := ht a
  rw [RingHom.comp_apply,ha,hc _ hd,hb] at hg
  exact hg

theorem climb (hr : r.Prime) (h : Path (r*n) ι Y) (P : Port T B)
    (hP : P.src≤old (r*n) 1)
    (h0 : P.ties (one 1) (Y 1))
    (hi : ∀ a, a∣n → P.ties (one (r*a)) (Y (r*a))) (d : ℕ) (hd : d∣n) :
    ∃ Q, P.rolls Q ∧ Q.src≤old (r*n) 1 ∧ Q.ties (one d) (Y d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : d=1
    · exact ⟨P,fun a => ⟨a,rfl,rfl⟩,hP,he.symm ▸ h0⟩
    obtain ⟨s,hs,t,ht⟩ := Nat.exists_prime_and_dvd he
    rw [mul_comm] at ht
    have ht0 : t ≠ 0 :=
      left_ne_zero_of_mul (ht ▸ ne_zero_of_dvd_ne_zero (odd_nz h.strip.odd) hd)
    have hlt : t<d := by rw [ht];exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero ht0) hs.one_lt
    have ht' : t∣n := dvd_trans (by rw [ht];exact dvd_mul_right _ _) hd
    obtain ⟨Q,hq,hQ,hq'⟩ := ih t hlt ht'
    have hds : t*s∣n := ht ▸ hd
    have hdsr : t*s*r∣r*n := by rw [mul_comm];exact mul_dvd_mul_left _ hds
    have hds' : t*s∣r*n := dvd_mul_of_dvd_right hds _
    obtain ⟨H,e,hu,-⟩ := h.edge r (t*s) hr hdsr
    obtain ⟨W,f,-,hv,-⟩ := h.edge s t hs hds'
    have hw := P.aligned hq (hi _ hds)
    rw [mul_comm r] at hw
    obtain ⟨S,hS,hS',hs'⟩ := Q.diamond e f ht0 ι hq' hw hu hv
    rw [ht]
    exact ⟨S,fun a => Q.aligned hS (hq a),hs' _ hQ (old_div hds'),hS'⟩

theorem finish (hr : r.Prime) (h : Path (r*n) ι Y) (P : Port T B)
    (hP : P.src≤old (r*n) 1)
    (h0 : P.ties (one 1) (Y 1))
    (hi : ∀ a, a∣n → P.ties (one (r*a)) (Y (r*a))) :
    Caught (r*n) Y := by
  have hfin (A : Finset ℕ) : ∃ Q, P.rolls Q ∧ Q.src≤old (r*n) 1 ∧
      ∀ d∈A, d∣n → Q.ties (one d) (Y d) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨P,fun a => ⟨a,rfl,rfl⟩,hP,by simp⟩
    | @insert d a _ ih =>
      obtain ⟨Q,hq,hQ,hq'⟩ := ih
      by_cases hd : d∣n
      · obtain ⟨S,hs,hS,ht⟩ := climb hr h Q hQ (P.aligned hq h0)
          (fun a ha => P.aligned hq (hi a ha)) d hd
        refine ⟨S,fun a => Q.aligned hs (hq a),hS,?_⟩
        intro b hb hbn
        rcases Finset.mem_insert.mp hb with (rfl|hb)
        · exact ht
        exact Q.aligned hs (hq' b hb hbn)
      refine ⟨Q,hq,hQ,?_⟩
      intro b hb hbn
      rcases Finset.mem_insert.mp hb with (rfl|hb)
      · exact False.elim (hd hbn)
      exact hq' b hb hbn
  obtain ⟨Q,hq,hQ,hq'⟩ := hfin n.divisors
  refine ⟨Q,hQ,?_⟩
  intro d hd
  by_cases hrd : r∣d
  · obtain ⟨w,rfl⟩ := hrd
    exact P.aligned hq (hi w ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd))
  have hdn : d∣n := (hr.coprime_iff_not_dvd.mpr hrd).symm.dvd_of_dvd_mul_left hd
  exact hq' d (Nat.mem_divisors.mpr ⟨hdn,(odd_nz h.strip.odd)⟩) hdn

theorem Path.all (h : Path n ι Y) : Caught n Y := by
  induction n using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    by_cases he : n=1
    · subst n
      obtain ⟨P,hP,ht⟩ := of_image (pane 1) (pane_inj one_ne_zero)
        (at₀ ι (Y 1)) h.generic
      refine ⟨P,?_,?_⟩
      · let U := old 1 1
        let α : k →+* U := (emb.comp PowerSeries.C).codRestrict U fun a => by
          obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
          rw [map_intCast]
          exact intCast_mem U _
        let x : U := ⟨one 1,old_div (dvd_refl 1)⟩
        have hg : pane 1=U.subtype.comp (at₀ α x) := by
          apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
          rw [RingHom.comp_apply,at₀_X,pane_X one_ne_zero]
          rfl
        rw [hP,hg]
        rintro _ ⟨p,rfl⟩
        exact (at₀ α x p).property
      intro d hd
      rw [Nat.eq_one_of_dvd_one hd]
      simpa only [pane_X one_ne_zero,at₀_X] using ht X
    obtain ⟨r,hr,t,ht⟩ := Nat.exists_prime_and_dvd he
    have ht0 : t≠0 := right_ne_zero_of_mul (ht ▸ (odd_nz h.odd))
    have hlt : t<n := by rw [ht];exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht0) hr.one_lt
    subst n
    obtain ⟨P,hP,hi⟩ := lift_old hr.ne_zero ht0 (ih t hlt h.strip)
    obtain ⟨H,e,hv,-,hw⟩ := h.edge r 1 hr (by rw [one_mul];exact dvd_mul_right _ _)
    rw [one_mul] at hv hw
    have hm : P.ties (one r) (Y r) := by simpa only [mul_one] using hi 1 (one_dvd t)
    obtain ⟨Q,hq,hq',hg⟩ := P.move h.strip.odd hP e ι hm
      (w:=Y (r*r)) (fun hh => hi r hh) hv (fun hh => hw (mul_dvd_mul_left r hh))
    exact finish hr h Q (hg _ (hP.trans (old_le _ _)) (old_div (one_dvd _)))
      hq' (fun a ha => P.aligned hq (hi a ha))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
