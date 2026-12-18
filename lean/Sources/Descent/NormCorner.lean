import ReceiverNormGrid

/-! RR24a. A cusp corner is forced without any shape assertion
about a classical modular polynomial. Once inverted, the relation
is monic in the outgoing ordinary j-coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial Polynomial.Bivariate
open scoped ENat Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
variable {r : ℕ} {H : BP}

theorem start {x : S} (hx : x.constantCoeff=0) (f : k[X]) :
    (spec x f).constantCoeff=f.coeff 0 := by
  have he : PowerSeries.constantCoeff.comp (spec x) = Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,spec_X,hx]
    change (0:k)=(X:k[X]).coeff 0
    simp
  exact RingHom.congr_fun he f

theorem start2 {x y : S} (hx : x.constantCoeff=0) (hy : y.constantCoeff=0) (f : BP) :
    (pair x y f).constantCoeff=(f.coeff 0).coeff 0 := by
  have he := congrArg (fun p => PowerSeries.constantCoeff (pair x y p))
    (X_mul_divX_add f)
  rw [map_add,map_mul,pair_X,pair_C,map_add,map_mul,hy,zero_mul,zero_add,start hx] at he
  exact he.symm

theorem order_force (n : ℕ) (f : k[X])
    (h : (n:ℕ∞)≤(spec reducedJ f).order) : X^n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (spec reducedJ f).order :=
      (show (1:ℕ∞)≤↑(n+1) from by exact_mod_cast Nat.succ_pos n).trans h
    have hx : reducedJ.constantCoeff=0 :=
      PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp ordJ.ge
    obtain ⟨g,rfl⟩ := X_dvd_iff.mpr ((start hx f).symm.trans
      (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp h1))
    rw [Nat.cast_succ,map_mul,spec_X,PowerSeries.order_mul,ordJ,add_comm] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih g ((ENat.add_le_add_iff_left (by norm_num : (1:ℕ∞)≠⊤)).mp h))

theorem unroll {x y : S} (e : pair x y H=0) :
    (spec x (H.coeff 0)).order = y.order+(pair x y H.divX).order := by
  have he := congrArg (pair x y) (X_mul_divX_add H)
  rw [map_add,map_mul,pair_X,pair_C,e,add_comm,add_eq_zero_iff_eq_neg] at he
  rw [he,PowerSeries.order_neg,PowerSeries.order_mul]

namespace Equation
variable (e : Equation r H)
include e

theorem right_corner : H.coeff 0=(X:k[X])^(r+1) := by
  have hpr := e.prime
  have hx : reducedJ.constantCoeff=0 :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp ordJ.ge
  have hy : (col r).constantCoeff=0 :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp
      ((show (1:ℕ∞) ≤ r from by exact_mod_cast hpr.one_le).trans (ord_col hpr.ne_zero).ge)
  have h0 : (H.coeff 0).coeff 0=0 :=
    (start2 hy hx H).symm.trans (by rw [e.up,map_zero])
  have h1 : 1 ≤ (pair reducedJ (col r) H.divX).order := by
    apply PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    rw [start2 hx hy,←start2 hy hx]
    apply PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp
    intro h
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr h0
    have ha := unroll e.up
    rw [hg,map_mul,spec_X,PowerSeries.order_mul,ord_col hpr.ne_zero,ordJ,h,add_zero] at ha
    have hh : (r:ℕ∞) ≤ 1 := (le_self_add).trans ha.le
    have hr : r ≤ 1 := by exact_mod_cast hh
    exact hpr.one_lt.not_ge hr
  have hd : (X:k[X])^(r+1) ∣ H.coeff 0 := order_force _ _ (by
    rw [unroll e.down,ord_col hpr.ne_zero,Nat.cast_succ]
    exact add_le_add le_rfl h1)
  have hn : H.coeff 0≠0 := by
    intro h
    have hzero := e.up
    have he := congrArg (pair (col r) reducedJ) (X_mul_divX_add H)
    rw [map_add,map_mul,pair_X,h,map_zero,map_zero,add_zero,hzero] at he
    have hh : H.divX≠0 := fun hu => e.nz (by
      simpa only [h,map_zero,hu,mul_zero,add_zero] using (X_mul_divX_add H).symm)
    have jnz : reducedJ ≠ 0 := fun hz => one_ne_zero (at_lead.symm.trans (by rw [hz,map_zero]))
    have hv := above hh hpr e.odd ((mul_eq_zero.mp he).resolve_left jnz)
    rw [natDegree_divX_eq_natDegree_tsub_one,e.degree] at hv
    omega
  have he : (H.coeff 0).natDegree ≤ r+1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [←Sheet.transpose,coeff_eq_zero_of_natDegree_lt (e.lat.trans_lt hi),coeff_zero]
  obtain ⟨c,hc⟩ := hd
  have hc0 : c≠0 := fun h => hn (by rw [hc,h,mul_zero])
  rw [hc,natDegree_mul (pow_ne_zero _ X_ne_zero) hc0,natDegree_X_pow] at he
  have hc1 := eq_C_of_natDegree_eq_zero (show c.natDegree=0 by omega)
  have hne : c.coeff 0 ≠ 0 := fun h => hc0 (hc1.trans (by rw [h,map_zero]))
  have hu (a:k) (ha:a≠0) : a=1 := by
    fin_cases a
    · exact False.elim (ha rfl)
    · rfl
  rw [hc,hc1,hu _ hne,map_one,mul_one]

theorem opposite : Equation r (swap H) :=
  ⟨e.prime,e.odd,(fun hz => e.nz (swap.injective (hz.trans (map_zero _).symm))),
    e.lat,by rw [swap_swap_apply];exact e.lon,
    (pair_swap _ _ _).trans e.down,(pair_swap _ _ _).trans e.up⟩

theorem left_corner : (swap H).coeff 0=(X:k[X])^(r+1) := e.opposite.right_corner

end Equation
#print axioms Equation.right_corner
#print axioms Equation.left_corner
end DotsCurve.Center.Receiver.CM.QSeries.Spoke

end

/-! RR24b. The entire local geometric branch set in characteristic two,
without a preassigned action on the r outgoing labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial
open scoped Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n m : ℕ} {H : BP}

theorem col_mul (hm : m≠0) (hn : n≠0) :
    PowerSeries.expand m hm (col n) = col (m*n) := by
  rw [col,dite_eq_left hn,col,dite_eq_left (mul_ne_zero hm hn),PowerSeries.expand_mul]

def clock (n : ℕ) (hn : n≠0) (a : C₂) : T →+* T :=
  (PowerSeries.expand (R:=C₂) n hn).toRingHom.comp (PowerSeries.rescale a)

theorem clock_inj (hn : n≠0) {a : C₂} (ha : a≠0) : Function.Injective (clock n hn a) := by
  intro x y h
  apply PowerSeries.rescale_injective ha
  apply PowerSeries.ext
  intro i
  change PowerSeries.expand n hn (PowerSeries.rescale a x)=
    PowerSeries.expand n hn (PowerSeries.rescale a y) at h
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (n*i)) h

def seed (n : ℕ) (a : C₂) : T :=
  if hn:n≠0 then clock n hn a (emb reducedJ) else 0

theorem bare (hn : n≠0) : seed n 1 = emb (col n) := by
  rw [seed,dite_eq_left hn,clock,RingHom.comp_apply,PowerSeries.rescale_one,RingHom.id_apply,
    col,dite_eq_left hn,emb,PowerSeries.map_expand]
  rfl

theorem ray (hn : n≠0) (a : C₂) : PowerSeries.coeff n (seed n a) = a := by
  rw [seed,dite_eq_left hn]
  change PowerSeries.coeff n (PowerSeries.expand n hn (PowerSeries.rescale a (emb reducedJ))) = a
  have h := PowerSeries.coeff_expand_mul n hn (PowerSeries.rescale a (emb reducedJ)) 1
  rw [mul_one] at h
  rw [h,PowerSeries.coeff_rescale,emb,PowerSeries.coeff_map,
    at_lead,map_one,pow_one,mul_one]

theorem clocks (hn : n≠0) (a : C₂) (p : T) :
    PowerSeries.rescale a (PowerSeries.expand n hn p) =
    PowerSeries.expand n hn (PowerSeries.rescale (a^n) p) := by
  apply PowerSeries.ext
  intro i
  by_cases hi : n∣i
  · obtain ⟨j,rfl⟩ := hi
    rw [PowerSeries.coeff_rescale,PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul,PowerSeries.coeff_rescale,pow_mul]
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_expand_of_not_dvd _ _ _ hi,
    PowerSeries.coeff_expand_of_not_dvd _ _ _ hi,mul_zero]

theorem seed_rescale (a b : C₂) (n : ℕ) :
    PowerSeries.rescale b (seed n a) = seed n (a*b^n) := by
  unfold seed
  split
  · rename_i hn
    change PowerSeries.rescale b (PowerSeries.expand n hn (PowerSeries.rescale a (emb reducedJ)))=
      PowerSeries.expand n hn (PowerSeries.rescale (a*b^n) (emb reducedJ))
    rw [clocks,PowerSeries.rescale_rescale]
  exact map_zero _

theorem seed_clock (hn : n≠0) (hm : m≠0) (a b : C₂) :
    clock n hn b (seed m a)=seed (n*m) (a*b^m) := by
  change PowerSeries.expand n hn (PowerSeries.rescale b (seed m a))=_
  rw [seed_rescale,seed,dite_eq_left hm,seed,dite_eq_left (mul_ne_zero hn hm),clock,clock,
    RingHom.comp_apply,RingHom.comp_apply]
  exact (PowerSeries.expand_mul n hn m hm _).symm

theorem clock_base (hn : n≠0) (hm : m≠0) (a : C₂) :
    clock n hn a (emb (col m))=seed (n*m) (a^m) := by
  rw [←bare hm,seed_clock hn hm,one_mul]

theorem clock_rot (hn : n≠0) (a ζ : C₂) (i : ℕ) :
    clock n hn a (rot ζ i reducedJ) = seed n (a*ζ^i) := by
  rw [seed,dite_eq_left hn,rot,clock,RingHom.comp_apply,RingHom.comp_apply,
    clock,RingHom.comp_apply,PowerSeries.rescale_rescale,mul_comm]

def route (r : ℕ) (ζ : C₂) : Option (Fin r) → T
  | none => emb (col (r^2))
  | some i => rot ζ i.val reducedJ

theorem route_inj (hr : Nat.Prime r) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) :
    Function.Injective (route r ζ) := by
  have h (i : Fin r) : emb (col (r^2)) ≠ rot ζ i.val reducedJ := by
    intro he
    have ht : PowerSeries.coeff 1 (col (r^2))=0 :=
      (PowerSeries.order_eq_nat.mp (ord_col (pow_ne_zero _ hr.ne_zero))).2 1
        (by nlinarith [hr.one_lt])
    have hv := congrArg (PowerSeries.coeff 1) he
    rw [rotate,at_lead,pow_one,map_one,mul_one,emb,PowerSeries.coeff_map,ht,map_zero] at hv
    exact (pow_ne_zero _ (hζ.ne_zero hr.ne_zero)) hv.symm
  rintro (_|i) (_|j) hv
  · rfl
  · exact (h j hv).elim
  · exact (h i hv.symm).elim
  exact congrArg some (Fin.ext ((different hζ) (Finset.mem_range.mpr i.isLt)
    (Finset.mem_range.mpr j.isLt) hv))

namespace Equation
variable (e : Equation r H)
include e

theorem routes {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) (i : Option (Fin r)) :
    (H.map (emb.comp (spec (col r)))).eval (route r ζ i)=0 := by
  have hz := e.up
  change H.eval₂ (spec (col r)) reducedJ=0 at hz
  cases i with
  | none =>
    change (H.map (emb.comp (spec (col r)))).eval (emb (col (r^2)))=0
    let u := PowerSeries.expand (R:=k) r e.prime.ne_zero
    have ht : u reducedJ = col r := by rw [col,dite_eq_left e.prime.ne_zero]
    have hh : u (col r) = col (r^2) := by rw [sq]; exact col_mul e.prime.ne_zero e.prime.ne_zero
    have he : u.toRingHom.comp (spec reducedJ)=spec (col r) := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      rw [RingHom.comp_apply,spec_X,spec_X]
      exact ht
    have hv := e.down
    change H.eval₂ (spec reducedJ) (col r)=0 at hv
    rw [eval_map,←hom_eval₂,←he,←hh]
    change emb (H.eval₂ (u.toRingHom.comp (spec reducedJ)) (u.toRingHom (col r)))=0
    rw [←hom_eval₂,hv,map_zero,map_zero]
  | some i =>
    have he : (rot ζ i.val).comp (spec (col r))=emb.comp (spec (col r)) := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      rw [RingHom.comp_apply,RingHom.comp_apply,spec_X]
      exact fixed hζ e.prime.ne_zero i.val
    rw [eval_map,←he,route,←hom_eval₂,hz,map_zero]

theorem classify {R : Type} [CommRing R] [IsDomain R] (μ : T →+* R)
    (hm : Function.Injective μ) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) (a : R) :
    (H.map (μ.comp (emb.comp (spec (col r))))).eval a=0 ↔
      ∃ i : Option (Fin r), a = μ (route r ζ i) := by
  let v i := μ (route r ζ i)
  have hv : Function.Injective v := hm.comp (route_inj e.prime hζ)
  let φ := μ.comp (emb.comp (spec (col r)))
  have hφ : Function.Injective φ := hm.comp (emb_inj.comp (spec_col e.prime.ne_zero))
  let p := H.map φ
  have hp : p≠0 := mt (Polynomial.map_eq_zero_iff hφ).mp e.nz
  have hd : p.natDegree=r+1 := (natDegree_map_eq_of_injective hφ H).trans e.degree
  have hz (i : Option (Fin r)) : p.eval (v i)=0 := by
    change (H.map (μ.comp (emb.comp (spec (col r))))).eval (μ (route r ζ i))=0
    rw [←Polynomial.map_map,eval_map,eval₂_at_apply,e.routes hζ i,map_zero]
  let J := Finset.univ.image v
  have hc : J.card=r+1 := by rw [show J=Finset.univ.image v from rfl,
    Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_option,Fintype.card_fin]
  have hl : J.val ≤ p.roots := by
    apply (Multiset.le_iff_subset J.nodup).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈J from hx)
    exact (mem_roots hp).mpr (hz i)
  have he : J.val=p.roots :=
    Multiset.eq_of_le_of_card_le hl ((Polynomial.card_roots' p).trans (hd.trans hc.symm).le)
  constructor
  · intro h
    have ha := (mem_roots hp).mpr h
    rw [←he] at ha
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show a∈J from ha)
    exact ⟨i,hi.symm⟩
  rintro ⟨i,rfl⟩
  exact hz i

end Equation
#print axioms Equation.routes
#print axioms Equation.classify
end DotsCurve.Center.Receiver.CM.QSeries.Spoke
