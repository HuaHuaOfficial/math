import ReceiverNormSeed
import Mathlib.RingTheory.Localization.Basic

/-! Localize the true ring of integral q-expansions by its primitive
elements modulo 2.  This is a generic stalk and not a CM-point residue
field; it retains nilpotents so the resulting saturation costs no
untracked power of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Polynomial Spoke Sheet Cascade
open scoped Classical
local notation "I" => PowerSeries ℤ
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {N n r d : ℕ}

def room (N : ℕ) := Subring.closure {x : I | ∃ d, d ∣ N ∧ x=axis d}

def live (N d : ℕ) : room N := if hd:d∣N then ⟨axis d,Subring.subset_closure ⟨_,hd,rfl⟩⟩ else 0
def light (N : ℕ) : room N →+* S := ink.comp (room N).subtype

theorem live_eq (h : d ∣ N) : (room N).subtype (live N d) = axis d := by
  rw [live,dite_eq_left h];rfl
theorem light_eq (hn : N≠0) (h : d∣N) : light N (live N d)=col d := by
  rw [light,RingHom.comp_apply,live_eq h,axis_ink (ne_zero_of_dvd_ne_zero hn h)]

def away (N : ℕ) : Submonoid (room N) where
  carrier := {p | light N p≠0}
  one_mem' := by change light N 1 ≠ 0;rw [map_one];exact one_ne_zero
  mul_mem' {a b} ha hb := by
    change light N (a*b)≠0
    rw [map_mul]
    exact mul_ne_zero ha hb

abbrev quotient (N : ℕ) := ↥(room N) ⧸ Ideal.span ({(2:room N)} : Set (room N))
def res (N:ℕ) : room N →+* quotient N := Ideal.Quotient.mk _
def denom (N:ℕ) := (away N).map (res N)
abbrev box (N:ℕ) := Localization (denom N)
def warp (N:ℕ) : room N →+* box N :=
  (algebraMap (quotient N) (box N)).comp (res N)
theorem res_zero (x : room N) : res N x=0 ↔ 2 ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
theorem warp_two (N : ℕ) : warp N 2=0 := by
  rw [warp,RingHom.comp_apply,(res_zero _).mpr (dvd_refl _),map_zero]
theorem scalar_two (N:ℕ) : (2:box N)=0 := (map_ofNat (warp N) 2).symm.trans (warp_two N)
theorem is_good {p : room N} (hp : light N p≠0) : IsUnit (warp N p) :=
  IsLocalization.map_units (box N) (⟨res N p,p,hp,rfl⟩ : denom N)
theorem lower {x : room N} (hx : warp N x=0) :
    ∃ a b : room N, light N a≠0 ∧ a*x=2*b := by
  obtain ⟨⟨_,p,hp,rfl⟩,hz⟩ :=
    (IsLocalization.map_eq_zero_iff (denom N) (box N) (res N x)).mp hx
  change res N p*res N x=0 at hz
  rw [←map_mul,res_zero] at hz
  exact ⟨p,hz.choose,hp,hz.choose_spec⟩

def iTwo (N : ℕ) : k →+* box N := by
  let f := Int.castRingHom k
  let g := Int.castRingHom (box N)
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro a ha
    have h : (a:k)=0 := RingHom.mem_ker.mp ha
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h
    refine RingHom.mem_ker.mpr ?_
    change (a:box N)=0
    rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,scalar_two,zero_mul]
  exact f.liftOfSurjective ZMod.intCast_surjective ⟨g,hker⟩

def proxy : Polynomial ℤ →+* k[X] := Polynomial.mapRingHom (Int.castRingHom k)
theorem proxy_X : proxy X = X := Polynomial.map_X _
theorem proxy_C (a : ℤ) : proxy (C a) = C (a:k) := Polynomial.map_C _
theorem proxy_onto : Function.Surjective proxy := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,map_add ..⟩
  | monomial n c =>
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective c
    exact ⟨C a * X^n,by rw [map_mul,map_pow,proxy_X,proxy_C,C_mul_X_pow_eq_monomial]⟩

theorem proxying {A : Type} [CommRing A] (f : room N →+* A) (ι : k →+* A) (x : room N) :
    (at₀ ι (f x)).comp proxy = f.comp (eval₂RingHom (Int.castRingHom _) x) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  rw [RingHom.comp_apply,RingHom.comp_apply,proxy_X,at₀_X]
  exact (congrArg f (eval₂_X _ _)).symm

theorem generic (hN : N≠0) (h : d∣N) (p : k[X]) (hp:p≠0) :
    IsUnit (at₀ (iTwo N) (warp N (live N d)) p) := by
  obtain ⟨q,rfl⟩ := proxy_onto p
  rw [←RingHom.comp_apply,proxying,RingHom.comp_apply]
  apply is_good
  rw [←RingHom.comp_apply,←proxying _ PowerSeries.C,RingHom.comp_apply,light_eq hN h]
  exact fun hz => hp (spec_col (ne_zero_of_dvd_ne_zero hN h) (hz.trans (map_zero _).symm))

section two
variable {A B : Type} [CommRing A] [CommRing B]

def splitRow (b : Grid n ℤ) (x:A) : A[X] :=
  ∑ j, C (∑ i, (b j i:A) * x^i.val) * X^j.val

theorem split_val (b : Grid n ℤ) (x y:A) :
    (splitRow b x).eval y = ∑ j, ∑ i, (b j i:A)*(x^i.val*y^j.val) := by
  simp only [splitRow,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,mul_assoc]

theorem split_map (b : Grid n ℤ) (x:A) (φ:A→+*B) (ι:k→+*B) :
    (splitRow b x).map φ = modAt (sheet (fun j i => (b j i:k))) ι (φ x) := by
  simp only [splitRow,modAt,sheet,row,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,map_sum,map_mul,map_pow,
    Polynomial.map_intCast,at₀_X,map_intCast]

theorem split_both [IsDomain A] {p : A[X]} {x y:A} (hx:p.eval x=0) (hy:p.eval y=0) (hne:x≠y) :
    (cutting p y).eval x=0 := by
  have he := congrArg (Polynomial.eval x)
    (mul_divByMonic_eq_iff_isRoot.mpr (show IsRoot p y from hy))
  rw [eval_mul,eval_sub,eval_X,eval_C,hx] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

theorem reduce_val (φ : A →+* B) {p : A[X]} {x : A} (he:p.eval x=0) :
    (p.map φ).eval (φ x)=0 := by rw [eval_map,eval₂_at_apply,he,map_zero]
end two

theorem split_eq {b : Grid n ℤ} {x y : room N} {a c : I}
    (hx : (room N).subtype x=a) (hy : (room N).subtype y=c)
    (he : applyAt a c (sheet b)=0) : (splitRow b x).eval y=0 := by
  apply (show Function.Injective (room N).subtype from Subtype.val_injective)
  rw [split_val,map_zero]
  rw [applyAt,assemble] at he
  simpa only [map_sum,map_mul,map_pow,map_intCast,hx,hy,Int.coe_castRingHom] using he

theorem pathway {B:Type} [CommRing B] (hN:N≠0) (hn : Odd n) (hdn:n∣N)
    (f : room N→+*B) (ι:k→+*B)
    (hgen : ∀ a:k[X], a≠0 → IsUnit (at₀ ι (f (live N n)) a)) :
    Cascade.Path n ι (fun d => f (live N d)) := by
  refine ⟨hn,hgen,?_⟩
  intro s t hs ht
  have hs' : Odd s := by
    obtain ⟨b,hb⟩ := ht
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp (hb ▸ hn)).1).2
  have hd := dvd_trans ht hdn
  have hdo := dvd_trans (dvd_mul_right t s) hd
  have hdo' := ne_zero_of_dvd_ne_zero hN hdo
  letI : Fact s.Prime := ⟨hs⟩
  obtain ⟨b,e,h,h'⟩ := root hs
  have hh : ∀ a, a*s ∣ N → (splitRow b (live N (a*s))).eval (live N a)=0 ∧
        (splitRow b (live N a)).eval (live N (a*s))=0 := by
    intro a ha
    have ha' := dvd_trans (dvd_mul_right a s) ha
    have ha₀ := ne_zero_of_dvd_ne_zero hN ha'
    have h₁ := shifted ha₀ h
    have h₂ := shifted ha₀ h'
    have hz : PowerSeries.expand a ha₀ (Wheel.dil s) = axis (a*s) := by
      rw [axis,dite_eq_left (mul_ne_zero ha₀ hs.ne_zero),PowerSeries.expand_mul]
      rfl
    have hx : PowerSeries.expand a ha₀ inverseJ = axis a := by rw [axis,dite_eq_left ha₀]
    rw [hz,hx] at h₁ h₂
    exact ⟨split_eq (live_eq ha) (live_eq ha') h₂,split_eq (live_eq ha') (live_eq ha) h₁⟩
  refine ⟨_,e.good hs',?_,?_,?_⟩
  · rw [←split_map]
    exact reduce_val _ (hh t hd).1
  · rw [←split_map]
    exact reduce_val _ (hh t hd).2
  intro ht'
  have ht'' := dvd_trans ht' hdn
  have hu : live N t ≠ live N (t*s*s) := by
    intro heq
    have h₁ := congrArg (room N).subtype heq
    rw [live_eq hdo,live_eq ht''] at h₁
    have hv := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hdo') hs.one_lt
    exact axis_ne hdo' (ne_zero_of_dvd_ne_zero hN ht'')
      (hv.trans (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (mul_ne_zero hdo' hs.ne_zero))
        hs.one_lt)).ne h₁
  rw [←split_map,←cutting_map]
  exact reduce_val _ (split_both (hh t hd).1 (hh (t*s) ht'').2 hu)

#print axioms lower
#print axioms generic
#print axioms pathway
end DotsCurve.Center.Receiver.CM.QSeries.Quay
