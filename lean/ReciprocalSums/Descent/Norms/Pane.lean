import ReciprocalSums.Descent.Norms.Cross
import ReciprocalSums.Descent.Norms.Join

/-! Formal symbols tied to arbitrary specializations, including nonreduced
rings at the generic 2-adic point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
open Polynomial Spoke
open scoped Classical
local notation "k" => ZMod 2
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n d : ℕ} {H : BP} {B : Type} [CommRing B]

def one (n : ℕ) := seed n 1
def pane (n : ℕ) := emb.comp (spec (col n))

theorem pane_X (hn : n≠0) : pane n X=one n := by
  rw [one,bare hn,pane,RingHom.comp_apply,spec_X]

theorem pane_inj (hn : n≠0) : Function.Injective (pane n) :=
  emb_inj.comp (spec_col hn)

theorem turn {n r : ℕ} (hn : n≠0) (hr : r≠0) :
    (clock n hn 1).comp (pane r) = pane (n*r) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  rw [RingHom.comp_apply,pane_X hr,pane_X (mul_ne_zero hn hr),one,one,seed_clock hn hr,one_pow,mul_one]

theorem pane_one : pane 1=emb.comp (spec reducedJ) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  rw [pane_X one_ne_zero,RingHom.comp_apply,spec_X,one,bare one_ne_zero]
  rw [col,dite_eq_left one_ne_zero,PowerSeries.expand_one_apply]

theorem scale {n d r : ℕ} (hn : n≠0) (hd : d≠0) (hr : r≠0)
    (h : (H.map (pane r)).eval (one d)=0) :
    (H.map (pane (n*r))).eval (one (n*d))=0 := by
  have hu : clock n hn 1 (one d)=one (n*d) := by rw [one,one,seed_clock hn hd,one_pow,mul_one]
  rw [←turn hn hr,←hu,←Polynomial.map_map,eval_map,eval₂_at_apply,h,map_zero]

theorem from_high (e : Equation r H) (hn : n≠0) :
    (H.map (pane (n*r))).eval (one n)=0 := by
  have hh : (H.map (pane r)).eval (one 1)=0 := by
    rw [←pane_X one_ne_zero,pane_one,RingHom.comp_apply,spec_X,pane,
      ←Polynomial.map_map,eval_map,eval₂_at_apply,eval_map]
    exact (congrArg emb e.up).trans (map_zero _)
  simpa only [mul_one] using scale hn one_ne_zero e.prime.ne_zero hh

theorem from_low (e : Equation r H) (hn : n≠0) :
    (H.map (pane n)).eval (one (n*r))=0 := by
  have hh : (H.map (pane 1)).eval (one r)=0 := by
    rw [pane_one,one,bare e.prime.ne_zero,←Polynomial.map_map,eval_map,eval₂_at_apply,eval_map]
    exact (congrArg emb e.down).trans (map_zero _)
  simpa only [mul_one] using scale hn e.prime.ne_zero one_ne_zero hh

def at₀ (ι : k →+* B) (y : B) : k[X] →+* B := eval₂RingHom ι y

@[simp] theorem at₀_X (ι : k →+* B) (y : B) : at₀ ι y X=y := eval₂_X _ _

def modAt (H : BP) (ι : k →+* B) (y : B) := H.map (at₀ ι y)
def cutting (p : B[X]) (y : B) := p /ₘ (X-C y)

theorem cutting_map {R : Type} [CommRing R] (f : R →+* B) (p : R[X]) (y : R) :
    (cutting p y).map f = cutting (p.map f) (f y) := by
  rw [cutting,map_divByMonic _ (monic_X_sub_C y),Polynomial.map_sub,map_C,map_X,cutting]

theorem cutting_deg [Nontrivial B] (p : B[X]) (y : B) :
    (cutting p y).natDegree=p.natDegree-1 := by
  rw [cutting,natDegree_divByMonic p (monic_X_sub_C y),natDegree_X_sub_C]

theorem cutting_eval (e : Equation r H) :
    (cutting (H.map (pane r)) (one (r*r))).eval (one 1)=0 := by
  have h := from_low e e.prime.ne_zero
  have h' := from_high e one_ne_zero
  rw [one_mul] at h'
  have he := congrArg (Polynomial.eval (one 1))
    (mul_divByMonic_eq_iff_isRoot.mpr (show IsRoot (H.map (pane r)) (one (r*r)) from h))
  rw [eval_mul,eval_sub,eval_X,eval_C,h'] at he
  apply (mul_eq_zero.mp he).resolve_left
  intro hz
  have hh := congrArg (PowerSeries.coeff 1) (sub_eq_zero.mp hz)
  rw [one,one,ray one_ne_zero,bare (mul_ne_zero e.prime.ne_zero e.prime.ne_zero),emb,
    PowerSeries.coeff_map] at hh
  have hm : PowerSeries.coeff 1 (col (r*r))=0 :=
    (PowerSeries.order_eq_nat.mp (ord_col (mul_ne_zero e.prime.ne_zero e.prime.ne_zero))).2 1
      (e.prime.one_lt.trans_le (Nat.le_mul_of_pos_right r e.prime.pos))
  rw [hm,map_zero] at hh
  exact one_ne_zero hh

theorem fixed_at {a : C₂} (hζ : IsPrimitiveRoot a r) (g : T) (hg : g ∈ old n r) :
    PowerSeries.rescale a g=g := by
  let U := RingHom.eqLocus (PowerSeries.rescale a) (RingHom.id T)
  have hu : old n r ≤ U := by
    apply Subring.closure_le.mpr
    rintro _ ⟨d,_,rfl⟩
    change PowerSeries.rescale a (seed _ _)=seed _ _
    rw [seed_rescale,(hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _),mul_one]
  exact hu hg

theorem minimal (hr : r.Prime) (ho : Odd r) (hno : Odd n)
    (p : T[X]) (hp : p ≠ 0) (he : p.eval (one 1)=0) (hst : ∀ i, p.coeff i∈old n r) :
    (if r∣n then r else r+1) ≤ p.natDegree := by
  split
  · obtain ⟨ζ,hζ⟩ := angular r ho
    by_contra! h
    exact h.not_ge (radial_sum hp h.le hr ho one_ne_zero hr.not_dvd_one hζ
      (fun i => fixed_at hζ _ (hst i)) he).1.ge
  exact relative hr ho hno ‹¬r ∣ n› hp he hst

namespace Port
variable (P : Port T B)

def κ : k →+* P.src :=
  (emb.comp PowerSeries.C).codRestrict P.src fun a => by
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast]
    exact intCast_mem P.src _

def parcel (H : BP) (x : P.src) : P.src[X] := modAt H P.κ x

theorem parcel_base (x : P.src) (hx : P.src.subtype x=one n) (hn : n≠0) :
    (P.parcel H x).map P.src.subtype = H.map (pane n) := by
  have h : P.src.subtype.comp (at₀ P.κ x) = pane n := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,at₀_X,hx,pane_X hn]
  rw [parcel,modAt,Polynomial.map_map,h]

theorem parcel_value (x : P.src) (ι : k →+* B) :
    (P.parcel H x).map P.send = modAt H ι (P.send x) := by
  have h : P.send.comp (at₀ P.κ x) = at₀ ι (P.send x) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,at₀_X,at₀_X]
  rw [parcel,modAt,Polynomial.map_map,h,modAt]

theorem parcel_deg (e : Equation r H) (x : P.src)
    (hx : P.src.subtype x=one n) (hn : n≠0) :
    (P.parcel H x).natDegree=r+1 := by
  have hf : Function.Injective P.src.subtype := Subtype.val_injective
  rw [← natDegree_map_eq_of_injective hf,P.parcel_base x hx hn,
    natDegree_map_eq_of_injective (pane_inj hn),e.degree]

theorem move (hno : Odd n) (hP : P.src ≤ old n r)
    (e : Equation r H) (ι : k →+* B) {u v w : B}
    (hmark : P.ties (one r) u)
    (hw : r∣n → P.ties (one (r*r)) w)
    (huv : (modAt H ι u).eval v=0)
    (hwv : r∣n → (cutting (modAt H ι u) w).eval v=0) :
    ∃ Q : Port T B, P.rolls Q ∧ Q.ties (one 1) v ∧
      ∀ U : Subring T, P.src≤U → one 1∈U → Q.src≤U := by
  obtain ⟨x,hx,hx'⟩ := hmark
  have hd := P.parcel_deg e x hx e.prime.ne_zero
  have hs : ∃ g : P.src[X], g.natDegree=(if r∣n then r else r+1) ∧
      (g.map P.src.subtype).eval (one 1)=0 ∧ (g.map P.send).eval v=0 := by
    split
    · rename_i hr
      obtain ⟨b,hb,hb'⟩ := hw hr
      refine ⟨cutting (P.parcel H x) b,?_,?_,?_⟩
      · rw [cutting_deg,hd,Nat.add_sub_cancel]
      · rw [cutting_map,P.parcel_base x hx e.prime.ne_zero,hb]
        exact cutting_eval e
      rw [cutting_map,P.parcel_value x ι,hx',hb']
      exact hwv hr
    refine ⟨P.parcel H x,hd,?_,?_⟩
    · rw [P.parcel_base x hx e.prime.ne_zero]
      simpa only [one_mul] using (from_high e one_ne_zero)
    rw [P.parcel_value x ι,hx']
    exact huv
  obtain ⟨g,hdeg,hgx,hgy⟩ := hs
  have hg : g≠0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    split at hdeg <;> exact (Nat.ne_of_gt (by first | exact e.prime.pos | exact Nat.succ_pos _)) hdeg.symm
  rw [eval_map] at hgx hgy
  refine P.install _ _ g hg hgx hgy ?_
  intro p hp he
  have hf : Function.Injective P.src.subtype := Subtype.val_injective
  have hn : p.map P.src.subtype ≠ 0 := mt (Polynomial.map_eq_zero_iff hf).mp hp
  rw [hdeg,← natDegree_map_eq_of_injective hf p]
  refine minimal e.prime e.odd hno _ hn ?_ ?_
  · rw [eval_map]; exact he
  intro i
  rw [coeff_map]
  exact hP (p.coeff i).property
end Port
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Cascade
