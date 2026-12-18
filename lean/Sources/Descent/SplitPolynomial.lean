import ReceiverNormPass

/-! Kronecker's congruence at the true neighbour prime from the integral
two-sided identity. No class reciprocity or modularity input. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.Sheet.Kronecker
open Polynomial Polynomial.Bivariate Wheel UpperHalfPlane
open scoped Classical
local notation "IS" => PowerSeries ℤ
variable {r d:ℕ} [Fact r.Prime]
local notation "k" => ZMod r
local notation "S" => PowerSeries (ZMod r)
local notation "BP" => Polynomial (Polynomial (ZMod r))

theorem strip {x y : IS} {a b : Grid d ℤ} (h : layer x y a) (he : ∀ j i, a j i=(r:ℤ)*b j i) :
    layer x y b := by
  intro n
  apply mul_left_cancel₀ (show (r:ℤ)≠0 from Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero)
  rw [mul_zero,←h n]
  simp only [Finset.mul_sum,he,mul_left_comm]

theorem primitive_at {x y : IS} {a : Grid d ℂ} (h : layers x y a)
    {j i : Fin (d+1)} (hji : a j i ≠ 0) :
    ∃ b : Grid d ℤ, layers x y b ∧ ∃ l t', (b l t':ZMod r)≠0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hji
  let p : Grid d ℚ := fun l t' => f (a l t')
  have hp : layers x y p := ⟨linear h.1 f,linear h.2 f⟩
  obtain ⟨b,t,ht,he⟩ := clear p
  have hb : layers x y b := ⟨clear_layer hp.1 he,clear_layer hp.2 he⟩
  have hb0 : b j i ≠ 0 := by
    intro hz
    have hh := he j i
    rw [hz,Int.cast_zero,show p j i=1 from hf,mul_one] at hh
    exact ht (Nat.cast_eq_zero.mp hh.symm)
  let L (n : ℕ) := ∃ c : Grid d ℤ, layers x y c ∧ c j i≠0 ∧ (c j i).natAbs=n
  have hL : ∃ n, L n := ⟨_,b,hb,hb0,rfl⟩
  obtain ⟨c,hc,hc0,hc'⟩ := Nat.find_spec hL
  refine ⟨c,hc,?_⟩
  by_contra! hv
  have hm (l t' : Fin (d+1)) : (r:ℤ) ∣ c l t' :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp (hv l t')
  choose u hu using hm
  have hn : u j i≠0 := fun h0 => hc0 (by rw [hu,h0,mul_zero])
  have hmin := Nat.find_min' hL (show L (u j i).natAbs from
    ⟨u,⟨strip hc.1 hu,strip hc.2 hu⟩,hn,rfl⟩)
  rw [←hc',hu,Int.natAbs_mul] at hmin
  have hh := Int.natAbs_pos.mpr hn
  rw [Int.natAbs_natCast] at hmin
  exact (lt_mul_of_one_lt_left hh (Fact.out:r.Prime).one_lt).not_ge hmin

def spec (x : S) : k[X] →+* S := eval₂RingHom PowerSeries.C x
def pair (x y : S) : Polynomial (k[X]) →+* S := eval₂RingHom (spec x) y

@[simp] theorem spec_C (x : S) (a : k) : spec x (C a) = PowerSeries.C a :=
  eval₂_C _ _
@[simp] theorem spec_X (x : S) : spec x X = x := eval₂_X _ _
@[simp] theorem pair_C (x y : S) (a : k[X]) : pair x y (C a) = spec x a :=
  eval₂_C _ _
@[simp] theorem pair_X (x y : S) : pair x y X = y := eval₂_X _ _

theorem spec_inj {x : S} {t : ℕ} (ht : t≠0) (hx : x.order=t) :
    Function.Injective (spec x) := by
  have hzero : PowerSeries.constantCoeff x=0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.order_eq_nat.mp hx).2 0 (Nat.pos_of_ne_zero ht)
  have hpos : x≠0 := fun h =>
    (PowerSeries.order_eq_nat.mp hx).1 (by rw [h,map_zero])
  have he : PowerSeries.constantCoeff.comp (spec x)=Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,spec_X,hzero]
    change (0:k)=(X:k[X]).coeff 0
    simp
  have hz (p : k[X]) : spec x p=0 → p=0 := by
    induction p using Polynomial.recOnHorner with
    | M0 => simp
    | MC p a hp ha _ =>
      intro h
      have ht : (p+C a).coeff 0=0 := by
        change Polynomial.constantCoeff (p+C a)=0
        rw [←he,RingHom.comp_apply,h,map_zero]
      rw [coeff_add,hp,zero_add,coeff_C_zero] at ht
      exact (ha ht).elim
    | MX p _ ih =>
      intro h
      rw [map_mul,spec_X] at h
      rw [ih ((mul_eq_zero.mp h).resolve_right hpos),zero_mul]
  intro p q hp
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,hp,sub_self]))

theorem pair_swap (x y : S) (p : BP) :
    pair x y (swap p) = pair y x p := by
  let t := (pair x y).comp (swap (R:=k)).toRingHom
  have he : t=pair y x := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      change pair x y (swap (C X)) = pair y x (C X)
      rw [swap_X,pair_X,pair_C,spec_X]
    change pair x y (swap X) = pair y x X
    rw [swap_Y,pair_C,spec_X,pair_X]
  exact RingHom.congr_fun he p

theorem first_coefficient : PowerSeries.coeff 1 inverseJ = 1 := by
  have hδ : PowerSeries.coeff 1 delta = 1 := by
    apply Int.cast_injective (α:=ℂ)
    have hx := ModularForm.discriminant_qExpansion_coeff_one
    rw [← CuspForm.coe_discriminant,←delta_q,cx,PowerSeries.coeff_map] at hx
    simpa using hx
  have h₄ : PowerSeries.coeff 0 (four^3)=1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [four,sums]
  rw [← QSeries.integral,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hδ
  simpa [Finset.sum_range_succ,inverseJ_zero,h₄] using hδ

def qline (r:ℕ) : PowerSeries (ZMod r) := PowerSeries.map (algebraMap ℤ (ZMod r)) inverseJ

theorem ord : (qline r).order = (↑(1:ℕ)) := by
  rw [PowerSeries.order_eq_nat]
  constructor
  · rw [qline,PowerSeries.coeff_map,first_coefficient,map_one]
    exact one_ne_zero
  intro i hi
  rw [show i=0 by omega,qline,PowerSeries.coeff_map,inverseJ_zero,map_zero]

theorem pow_reduction :
    PowerSeries.map (algebraMap ℤ k) (dil r)=qline r^r := by
  rw [dil,PowerSeries.map_expand]
  have he := FiniteField.PowerSeries.expand_card (qline r)
  simpa only [ZMod.card,qline] using he

def arm (r:ℕ) : Polynomial (Polynomial (ZMod r)) := X-C (X^r)

theorem divide {H:BP} (h:pair (qline r) (qline r^r) H=0) : arm r ∣ H := by
  rw [arm,dvd_iff_isRoot,IsRoot]
  apply spec_inj (t:=1) (by decide) (ord (r:=r))
  rw [map_zero,←h]
  have he : (spec (qline r)).comp (evalRingHom (X^r))=pair (qline r) (qline r^r) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro P
      change spec (qline r) ((C P).eval (X^r))=pair (qline r) (qline r^r) (C P)
      rw [eval_C,pair_C]
    change spec (qline r) (X.eval (X^r))=pair (qline r) (qline r^r) X
    rw [eval_X,map_pow,spec_X,pair_X]
  exact RingHom.congr_fun he H

theorem both_divide {H:BP}
    (h:pair (qline r) (qline r^r) H=0) (h':pair (qline r^r) (qline r) H=0) :
    arm r*swap (arm r) ∣ H := by
  obtain ⟨G,hG⟩ := divide h
  have hn : pair (qline r^r) (qline r) (arm r)≠0 := by
    rw [arm,map_sub,pair_C,map_pow,spec_X,pair_X,sub_ne_zero]
    intro he
    have e := congrArg PowerSeries.order he
    rw [PowerSeries.order_pow,PowerSeries.order_pow,ord] at e
    simp only [nsmul_eq_mul] at e
    norm_cast at e
    rw [mul_one] at e
    exact ((Fact.out:r.Prime).one_lt.trans (lt_mul_of_one_lt_left
      (Fact.out:r.Prime).pos (Fact.out:r.Prime).one_lt)).ne e
  rw [hG,map_mul] at h'
  obtain ⟨R,hR⟩ := divide ((pair_swap _ _ G).trans ((mul_eq_zero.mp h').resolve_left hn))
  refine ⟨swap R,?_⟩
  rw [hG,mul_assoc,←map_mul,←hR,swap_swap_apply]

theorem arms_degree : (arm r*swap (arm r)).natDegree = r+1 := by
  have hd : (arm r).natDegree=1 := natDegree_X_sub_C _
  have ha : (arm r)≠0 := by intro h;rw [h,natDegree_zero] at hd;contradiction
  have hs : swap (arm r)≠0 := fun h => ha (swap.injective (h.trans (map_zero swap).symm))
  rw [natDegree_mul ha hs,hd]
  have hr : 0<r := (Fact.out:r.Prime).pos
  rw [arm,C_pow,map_sub,map_pow,swap_Y,swap_X,
    natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C,natDegree_X_pow];exact hr),
    natDegree_X_pow,add_comm]

theorem classify {H:BP} (hn:H≠0) (h₁:H.natDegree≤r+1)
    (h₂:(swap H).natDegree≤r+1)
    (hf:pair (qline r) (qline r^r) H=0) (hb:pair (qline r^r) (qline r) H=0) :
    ∃ c:k,c≠0 ∧ H=arm r*swap (arm r)*C (C c) := by
  obtain ⟨P,hP⟩ := both_divide hf hb
  have hu := left_ne_zero_of_mul (hP ▸ hn : arm r*swap (arm r)*P≠0)
  have hv := right_ne_zero_of_mul (hP ▸ hn : arm r*swap (arm r)*P≠0)
  have hw : swap P≠0 := fun h => hv (swap.injective (h.trans (map_zero swap).symm))
  rw [hP,natDegree_mul hu hv,arms_degree] at h₁
  rw [hP,map_mul,map_mul,swap_swap_apply,mul_comm (swap (arm r)),
    natDegree_mul hu hw,arms_degree] at h₂
  have hg := eq_C_of_natDegree_eq_zero (p:=P) (by omega)
  rw [hg,swap_C,natDegree_map] at h₂
  have hg' := eq_C_of_natDegree_eq_zero (p:=P.coeff 0) (by omega)
  have he : H=arm r*swap (arm r)*C (C ((P.coeff 0).coeff 0)) :=
    hP.trans (congrArg (fun Q:BP => arm r*swap (arm r)*Q) (hg.trans (congrArg C hg')))
  refine ⟨_,?_,he⟩
  intro h
  exact hn (by rw [he,h,map_zero,map_zero,mul_zero])


theorem grid_relation (r:ℕ) [Fact r.Prime] :
    ∃ (b : Grid (r+1) ℤ) (c:ZMod r), c≠0 ∧
      sheet (fun j i => (b j i:ZMod r))=arm r*swap (arm r)*C (C c) ∧
      ∀ z, ok r z → (sheet (fun j i => (b j i:ℂ))).evalEval
        (chartFn z) (chartFn (tile r none z)) = 0 := by
  obtain ⟨H,h0,h1,h2,h⟩ := Wheel.equation r
  let a := grid (r+1) H
  have ha : sheet a=H := sheet_grid h1 h2
  have hc : layers inverseJ (dil r) a := by
    constructor
    · rw [layer_equiv,ha]
      exact (Wheel.transfer r H).mpr (fun z hz => (h z hz.1 hz.2).1)
    rw [layer_equiv,ha]
    exact (Wheel.dual r H).mpr (fun z hz => (h z hz.1 hz.2).2)
  have he : ∃ j i, a j i≠0 := by
    by_contra! he
    apply h0
    rw [←ha]
    simp [sheet,row,he]
  obtain ⟨j,i,hji⟩ := he
  obtain ⟨b,hb,l,n,hln⟩ := primitive_at (r:=r) hc hji
  obtain ⟨c,hc',he'⟩ := classify (r:=r) (H:=sheet (fun j i => (b j i:ZMod r)))
    (by
      intro hh
      have hv := congrArg (fun a : Grid (r+1) (ZMod r) => a l n)
        (grid_sheet (fun j i => (b j i:ZMod r)))
      rw [hh] at hv
      apply hln
      exact hv.symm.trans (by simp [grid]))
    (sheet_deg _) (sheet_lat _)
    (by
      have ht := (layer_equiv _ _ _).mp (morph hb.1 (algebraMap ℤ (ZMod r)))
      rw [pow_reduction] at ht
      exact ht)
    (by
      have ht := (layer_equiv _ _ _).mp (morph hb.2 (algebraMap ℤ (ZMod r)))
      rw [pow_reduction] at ht
      exact ht)
  exact ⟨b,c,hc',he',(Wheel.transfer r _).mp
    ((layer_equiv _ _ _).mp (morph hb.1 (algebraMap ℤ ℂ)))⟩

theorem kronecker {B : Type} [Field B] (φ:k →+* B)
    (z:ℍ) (hz:ok r z) {x y:B}
    (hs:∀ c:Grid (r+1) ℤ,
      ∑ j,∑ i,(c j i:ℂ)*(chartFn z^i.val*chartFn (tile r none z)^j.val)=0 →
      ∑ j,∑ i,(c j i:B)*(x^i.val*y^j.val)=0) : y=x^r ∨ x=y^r := by
  obtain ⟨b,c,hc,he,h⟩ := grid_relation r
  let F := eval₂RingHom (eval₂RingHom φ x) y
  have hv : F (sheet (fun j i => (b j i:k)))=0 := by
    rw [show F=eval₂RingHom (eval₂RingHom φ x) y from rfl,assemble]
    simp only [map_intCast]
    exact hs b ((read _ _ _).symm.trans (h z hz))
  have h₁ : F X = y := eval₂_X _ _
  have h₂ : F (C X) = x := (eval₂_C _ _).trans (eval₂_X _ _)
  have h₃ : F (C (C c)) = φ c := (eval₂_C _ _).trans (eval₂_C _ _)
  have hu : φ c≠0 := fun h' => hc (φ.injective (h'.trans (map_zero φ).symm))
  rw [he,map_mul,map_mul,h₃] at hv
  have hm := (mul_eq_zero.mp hv).resolve_right hu
  have has : swap (arm r)=(C X:BP)-X^r := by
    rw [arm,C_pow,map_sub,map_pow,swap_Y,swap_X]
  rw [has,arm,C_pow,map_sub,map_pow,map_sub,map_pow,h₁,h₂,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hm
  exact hm

#print axioms first_coefficient
#print axioms classify
#print axioms grid_relation
#print axioms kronecker
end DotsCurve.Center.Receiver.CM.QSeries.Sheet.Kronecker