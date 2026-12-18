import ReceiverTateOpposite
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed


noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder IsUltrametricDist
local notation "K₂" => ℂ_[2]

theorem sub_norm_le {x y : K₂} {c : ℝ} (hx : ‖x‖≤c) (hy : ‖y‖≤c) : ‖x-y‖≤c := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem add_norm_le {x y : K₂} {c : ℝ} (hx : ‖x‖≤c) (hy : ‖y‖≤c) : ‖x+y‖≤c :=
  (norm_add_le_max _ _).trans (max_le hx hy)


end DotsCurve.Center.Receiver.CM.Tate

end


/-! Coordinates modulo signs. Project the full table, not a chosen
branch of each pair, before testing whether it survives modulo 2. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
local notation "K₂" => ℂ_[2]

theorem digit_fibre {n : ℕ} (u v : U n) :
    Dyadic.digit n u = Dyadic.digit n v ↔ u=v ∨ u= -v := by
  have hk : Dyadic.digit n (v⁻¹) = -Dyadic.digit n v := by
    apply eq_neg_of_add_eq_zero_left
    rw [←digit_mul,inv_mul_cancel]
    exact (digit_kernel _ _).mpr (.inl rfl)
  rw [← sub_eq_zero,sub_eq_add_neg,←hk,←digit_mul,digit_kernel]
  constructor
  · intro h
    rcases h with h|h
    · exact .inl (by simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using congrArg (·*v) h)
    · exact .inr (by simpa only [mul_assoc,inv_mul_cancel,mul_one,neg_one_mul] using congrArg (·*v) h)
  intro h
  rcases h with rfl|rfl
  · exact .inl (mul_inv_cancel _)
  exact .inr (by rw [neg_mul,mul_inv_cancel])

theorem no_sign_fixed {n : ℕ} (u : U n) : u≠ -u := by
  intro h
  have ht : (1:U n)= -1 := by simpa only [mul_neg,inv_mul_cancel] using congrArg (u⁻¹ * ·) h
  have hf : red (n+2) 1 = red (n+2) (-1) := by
    rw [map_neg,map_one];exact congrArg Units.val ht
  have hh := congrArg (ZMod.castHom (pow_dvd_pow 2 (show 2 ≤ n+2 by omega)) (ZMod (2^2))) hf
  simp only [map_neg,map_one] at hh
  exact (by decide : (1:ZMod 4)≠ -1) hh

theorem sum_digit {n : ℕ} (u : U n) (G : U n → K₂) :
    (∑ t, if Dyadic.digit n t=Dyadic.digit n u then G t else 0) = G u + G (-u) := by
  have hx (t : U n) : (if Dyadic.digit n t=Dyadic.digit n u then G t else 0) =
      (if t=u then G t else 0)+(if t= -u then G t else 0) := by
    simp only [digit_fibre]
    by_cases h : t=u
    · subst t;simp [no_sign_fixed]
    simp [h]
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  simp

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] {n : ℕ}

def groupAt (a : ClassGroup A → ℤ_[2]) (G : Disk A n → K₂) (j : M n) : K₂ :=
  ∑ d, if coord a d=j then G d else 0

variable [CharZero A] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) (B : Reps A N q) (σ : ℂ →+* K₂)
    (a : ClassGroup A → ℤ_[2])

theorem group_opposite (j : M n) (x : ClassGroup A → ℤ_[2]ˣ)
    (hx : ∀ c, red n (log4 (x c)) = red n (a c) - j) :
    groupAt a (etaSum S o B (eisLog σ)) j = foldRay S o B σ n x := by
  unfold groupAt Disk foldRay
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  dsimp only [coord,etaSum]
  have hp (u : U n) : red n (a c)-Dyadic.digit n u=j ↔
      Dyadic.digit n u=Dyadic.digit n (redU (n+2) (x c)) := by
    rw [digit_red,hx]
    constructor <;> intro h <;> linear_combination -h
  simp_rw [hp]
  rw [sum_digit (redU (n+2) (x c))
    (fun t => eisLog σ (etaF o S.e (B.rep c).val t))]
  have he (u : ℤ_[2]ˣ) : eisLog σ (etaF o S.e (B.rep c).val (redU (n+2) u)) =
      ray S o B σ n c u := by
    rw [etaF_red,ray,oddValue_at S o _ u.isUnit];rfl
  have hn : -redU (n+2) (x c)=redU (n+2) (-x c) := by
    apply Units.ext
    exact (map_neg (red (n+2)) ((x c):ℤ_[2])).symm
  rw [hn,he,he]

theorem lift_digits (j : M n) :
    ∃ x : ClassGroup A → ℤ_[2]ˣ, ∀ c, red n (log4 (x c)) = red n (a c) - j := by
  refine Classical.axiomOfChoice (r:=fun c v => red n (log4 v)=red n (a c)-j) ?_
  intro c
  obtain ⟨u,hu⟩ := digit_onto n (red n (a c)-j)
  obtain ⟨v,rfl⟩ := redU_onto (show 1≤n+2 by omega) u
  exact ⟨v,by rwa [←digit_red]⟩

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.group_opposite
end


/-! Modulo 2, having a nontrivial visibly changing coefficient is
stable after many prime deletions. A shift by the odd part of each
local exponent only permutes an additive circle, so no choice of a
preferred generator is used. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder IsUltrametricDist
local notation "K₂" => ℂ_[2]

variable {n : ℕ}

def PeriodAt (G : M n → K₂) (j : M n) := ∀ u, ‖G (u+j)-G u‖≤1/2

theorem PeriodAt.mul {G : M n → K₂} {j : M n} (p : PeriodAt G j) (b : M n) :
    PeriodAt G (j*b) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : M n)=b := ⟨b.val,ZMod.natCast_zmod_val b⟩
  induction a with
  | zero => intro x;simp
  | succ a ih =>
    intro x
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,←sub_add_sub_cancel
      (G (x+j*(a:M n)+j)) (G (x+j*(a:M n))) (G x)]
    exact add_norm_le (p _) (ih _)

theorem PeriodAt.enlarge {G : M n → K₂} {b c : ℤ_[2]} (p : PeriodAt G (red n b)) (h : b∣c) :
    PeriodAt G (red n c) := by
  obtain ⟨a,rfl⟩ := h
  rw [map_mul];exact p.mul _

def Bdd (G : M n → K₂) := ∀ t, ‖G t‖≤1

def alt (j : M n) (G : M n → K₂) := fun t => G (t+j)-G t

theorem Bdd.alt {G : M n → K₂} (h : Bdd G) (j : M n) : Bdd (alt j G) := fun t =>
  sub_norm_le (h _) (h _)

theorem PeriodAt.twice {G : M n → K₂} {j : M n}
    (p : PeriodAt (alt j G) j) (hg : Bdd G) : PeriodAt G (2*j) := by
  intro x
  rw [two_mul,← add_assoc,show G (x+j+j)-G x=
    (alt j G (x+j)-alt j G x)+2*(G (x+j)-G x) by unfold alt;ring]
  apply add_norm_le (p x)
  rw [norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (sub_norm_le (hg _) (hg _))

def stepAt (b : M n) (r : ℕ) (G : M n → K₂) :=
  fun j => G j - eisA K₂ r*G (j-b)+eisB K₂ r*G (j-b-b)

theorem odd_terms {r : ℕ} (h : Odd r) :
    ‖eisA K₂ r‖ ≤ 1/2 ∧ ‖eisB K₂ r‖=1 := by
  obtain ⟨a,ha⟩ := h
  have hn (x : ℕ) : ‖(x : K₂)‖≤1 := by
    rw [← map_natCast incl];rw [incl_norm];exact PadicInt.norm_le_one _
  have hu : ‖(r : K₂)‖=1 := by
    rw [ha,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_comm]
    apply one_plus
    rw [norm_mul,two_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by norm_num) (hn a)) (by norm_num)
  rw [eisA,eisB,norm_div,norm_div,norm_one,hu,div_one,div_one]
  refine ⟨?_,rfl⟩
  rw [ha,show (↑(2*a+1:ℕ):K₂)+1=2*(↑(a+1:ℕ):K₂) by (push_cast;ring),norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (hn _)

theorem Bdd.stepAt {G : M n → K₂} (hg : Bdd G) {r : ℕ} (h : Odd r)
    (b : M n) : Bdd (stepAt b r G) := by
  intro j
  apply add_norm_le
  · apply sub_norm_le (hg j)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans
      ((odd_terms h).1.trans (by norm_num))
  rw [norm_mul,(odd_terms h).2,one_mul]
  exact hg _

theorem step_period {G : M n → K₂} (hg : Bdd G) {r : ℕ} (hr : Odd r)
    (b : M n) (hn : ∀ x, ‖stepAt b r G x‖≤1/2) : PeriodAt G (2*b) := by
  intro x
  have hu := hn (x+2*b)
  rw [stepAt,show x+2*b-b=x+b by ring,add_sub_cancel_right] at hu
  have h₀ : eisB K₂ r = eisA K₂ r - 1 := by
    have h : (r:K₂)≠0 := Nat.cast_ne_zero.mpr hr.pos.ne'
    unfold eisA eisB
    field_simp <;> ring
  rw [h₀,show G (x+2*b)-eisA K₂ r*G (x+b)+(eisA K₂ r-1)*G x =
      G (x+2*b)-G x-eisA K₂ r*(G (x+b)-G x) by ring] at hu
  rw [←sub_add_cancel (G (x+2*b)-G x) (eisA K₂ r*(G (x+b)-G x))]
  apply add_norm_le hu
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sub_norm_le (hg _) (hg _))).trans
    (odd_terms hr).1

theorem local_multiple {b : ℤ_[2]} (hb : b ≠ 0) {j : ℕ} (hj : b.valuation<j) :
    2*b ∣ (2:ℤ_[2])^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hu : b ∣ (2:ℤ_[2])^b.valuation := by
    refine ⟨(↑((PadicInt.unitCoeff hb)⁻¹) : ℤ_[2]),?_⟩
    calc
      (2:ℤ_[2])^b.valuation = ((PadicInt.unitCoeff hb:ℤ_[2])*2^b.valuation) *
          (↑((PadicInt.unitCoeff hb)⁻¹) : ℤ_[2]) := by
        rw [mul_right_comm,Units.mul_inv,one_mul]
      _ = _ := by rw [← show b = (PadicInt.unitCoeff hb:ℤ_[2])*2^b.valuation from
          by simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec hb]
  rw [pow_add,pow_succ']
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 hu) _


theorem local_period {G : M n → K₂} {r : ℕ} {b : ℤ_[2]} (hg : Bdd G)
    (hr : Odd r) (hb : b≠0) :
    (∀ x, ‖stepAt (red n b) r G x‖≤1/2) ↔ PeriodAt G (red n (2^(b.valuation+1))) := by
  constructor
  · intro h
    apply PeriodAt.enlarge _ (local_multiple hb (Nat.lt_succ_self _))
    rw [map_mul,map_ofNat]
    exact step_period hg hr _ h
  intro h
  have hm : (2:ℤ_[2])^(b.valuation+1) ∣ 2*b := by
    rw [pow_succ']
    apply mul_dvd_mul_left
    refine ⟨(PadicInt.unitCoeff hb:ℤ_[2]),?_⟩
    rw [mul_comm]
    simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec hb
  have hp := h.enlarge hm
  rw [map_mul,map_ofNat] at hp
  intro x
  have hx := hp (x-red n b-red n b)
  rw [show x-red n b-red n b+2*red n b=x by ring] at hx
  have h₀ : eisB K₂ r = eisA K₂ r - 1 := by
    have h : (r:K₂)≠0 := Nat.cast_ne_zero.mpr hr.pos.ne'
    unfold eisA eisB
    field_simp <;> ring
  rw [stepAt,h₀,show ∀ R S T a : K₂, R-a*S+(a-1)*T=R-T-a*(S-T) by (intros;ring)]
  apply sub_norm_le hx
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sub_norm_le (hg _) (hg _))).trans
    (odd_terms hr).1

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.local_period
end


/-! The elementary polynomial identity detecting the sharp first moment
of a half-orbit. No bound depends on degree or class number. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Half
open scoped Classical
open Polynomial IsUltrametricDist
local notation "K₂" => ℂ_[2]
local notation "P₂" => Polynomial K₂

theorem ultra {ι : Type} (s : Finset ι) (f : ι → K₂) {b : ℝ} (hb : 0≤b)
    (h : ∀ i∈s, ‖f i‖≤b) : ‖∑ i ∈ s, f i‖≤b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_norm_le (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

def Ball (P : P₂) : Prop := ∀ n, ‖P.coeff n‖≤1

def Eq8 (P Q : P₂) : Prop := ∀ n, C8 (P.coeff n) (Q.coeff n)

theorem Eq8.refl (P : P₂) : Eq8 P P := fun _ => by simp [C8]

theorem Eq8.trans {P Q R : P₂} (h : Eq8 P Q) (g : Eq8 Q R) :
    Eq8 P R := fun n => (h n).trans (g n)

theorem Eq8.symm {P Q : P₂} (h : Eq8 P Q) : Eq8 Q P := fun n => (h n).symm

theorem Ball.one : Ball 1 := by
  intro n
  rw [coeff_one]; split <;> simp

theorem Ball.mul {P Q : P₂} (h : Ball P) (g : Ball Q) : Ball (P*Q) := by
  intro n
  rw [coeff_mul]
  apply ultra _ _ (by norm_num)
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (g _)).trans (h _)

theorem Eq8.mul {P Q R S : P₂} (hp : Eq8 P Q) (hr : Eq8 R S)
    (h : Ball P) (g : Ball S) : Eq8 (P*R) (Q*S) := by
  intro n
  rw [C8,coeff_mul,coeff_mul,← Finset.sum_sub_distrib]
  apply ultra _ _ (by norm_num)
  intro i _
  rw [show ∀ x y z t : K₂, x*z-y*t=x*(z-t)+(x-y)*t by (intros;ring)]
  apply add_norm_le
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (hr _)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (g _)).trans (hp _)

theorem prod_eq8 {ι : Type} (s : Finset ι) (f g : ι → P₂)
    (h : ∀ i, Ball (f i)) (k : ∀ i, Ball (g i)) (l : ∀ i, Eq8 (f i) (g i)) :
    Ball (∏ i∈s, f i) ∧ Ball (∏ i∈s, g i) ∧ Eq8 (∏ i∈s, f i) (∏ i∈s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using And.intro Ball.one (And.intro Ball.one (Eq8.refl 1))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact ⟨(h _).mul ih.1,(k _).mul ih.2.1,(l _).mul ih.2.2 (h _) ih.2.1⟩

def atom (a : K₂) : P₂ := 1-C a*X

theorem atom_zero (a : K₂) : (atom a).coeff 0=1 := by simp [atom]

theorem atom_succ (a : K₂) (n : ℕ) :
    (atom a).coeff (n+1) = -(if n=0 then a else 0) := by
  simp [atom,coeff_mul_X,coeff_C,Polynomial.coeff_one]

theorem atom_ball {a : K₂} (ha : ‖a‖≤1) : Ball (atom a) := by
  intro n
  cases n with
  | zero => simp [atom_zero]
  | succ n =>
    rw [atom_succ,norm_neg]
    split
    · exact ha
    simp

theorem atom_eq8 {a b : K₂} (h : C8 a b) : Eq8 (atom a) (atom b) := by
  intro n
  cases n with
  | zero => simp [C8,atom_zero]
  | succ n =>
    rw [atom_succ,atom_succ,C8]
    split
    · rw [neg_sub_neg,norm_sub_rev];exact h
    simp

theorem atom_comp (a : K₂) : (atom a).comp (-X) = atom (-a) := by
  simp [atom,sub_comp,mul_comp]

theorem atom_pair (a : K₂) : (atom a).comp (-X) * atom a = expand K₂ 2 (atom (a^2)) := by
  rw [atom_comp]
  simp only [atom,map_sub,map_one,map_mul,expand_C,expand_X,map_pow,map_neg]
  ring

theorem Eq8.expand2 {P Q : P₂} (h : Eq8 P Q) :
    Eq8 (expand K₂ 2 P) (expand K₂ 2 Q) := by
  intro n
  rw [coeff_expand (by norm_num : 0<2),coeff_expand (by norm_num : 0<2)]
  split
  · exact h _
  simp [C8]

theorem two_coeff {ι : Type} (s : Finset ι) (f : ι → P₂)
    (h : ∀ i, (f i).coeff 0=1) :
    (∏ i∈s, f i).coeff 0=1 ∧ (∏ i∈s, f i).coeff 1=∑ i∈s, (f i).coeff 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      ih.1,ih.2,h,add_comm]

end DotsCurve.Center.Receiver.CM.Tate.Half
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.prod_eq8
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.two_coeff
end

/-! A 2-adic symmetric product test. The norm of the coefficient of X
is determined by that of X^(2N) in the full product even though reducing
modulo the maximal ideal would annihilate this first coefficient. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Half
open scoped Classical
open Polynomial IsUltrametricDist
local notation "K₂" => ℂ_[2]
local notation "P₂" => Polynomial K₂

theorem neg_coeff (P : P₂) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1)^j*P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ig => rw [add_comp,coeff_add,ih,ig,coeff_add,mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      show (-X:P₂) = C (-1)*X by simp,mul_pow,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul,coeff_C_mul,coeff_X_pow]
    by_cases hj : j=m
    · subst j;simp [mul_comm]
    simp [hj]

def pair (P : P₂) := P.comp (-X) * P
def cross (P : P₂) (j i : ℕ) := (-1:K₂)^i*P.coeff i*P.coeff (2*j-i)

theorem cross_symm (P : P₂) {j i : ℕ} (hi : i≤2*j) :
    cross P j (2*j-i) = cross P j i := by
  have he : (-1:K₂)^(2*j-i) = (-1)^i := by
    apply mul_right_cancel₀ (show (-1:K₂)^i ≠ 0 from pow_ne_zero _ (by norm_num))
    rw [←pow_add,Nat.sub_add_cancel hi,←pow_add,←two_mul,pow_mul,pow_mul]
    simp
  rw [cross,cross,he,Nat.sub_sub_self hi];ring

theorem pair_coeff (P : P₂) (j : ℕ) :
    (pair P).coeff (2*j) =
      (-1)^j*(P.coeff j)^2+2*∑ i∈Finset.range j, cross P j i := by
  have h : (pair P).coeff (2*j) = ∑ i∈Finset.range (2*j+1), cross P j i := by
    rw [pair,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [neg_coeff,cross]
  rw [h,show 2*j+1=j+(j+1) by omega,Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i => cross P j (j+i)) (j+1)]
  have ht : (∑ i∈Finset.range (j+1), cross P j (j+(j+1-1-i)))=
      ∑ i∈Finset.range (j+1), cross P j i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [show j+(j+1-1-i)=2*j-i by omega,cross_symm _ (by omega)]
  rw [ht,Finset.sum_range_succ,show cross P j j=(-1)^j*(P.coeff j)^2 by
    (rw [cross,show 2*j-j=j by omega];ring)]
  ring

theorem cross_norm (P : P₂) (j i : ℕ) :
    ‖cross P j i‖=‖P.coeff i‖*‖P.coeff (2*j-i)‖ := by
  rw [cross,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

theorem pair_diag {P : P₂} (hp : Ball P) (j : ℕ) :
    ‖(pair P).coeff (2*j)-(-1)^j*P.coeff j^2‖≤1/2 := by
  rw [pair_coeff,add_sub_cancel_left,norm_mul,two_norm]
  apply mul_le_of_le_one_right (by norm_num)
  apply ultra _ _ (by norm_num)
  intro i _
  rw [cross_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hp _)).trans (hp _)

def Lead (N : ℕ) (P : P₂) :=
  (∀ i, 0 < i → i < N → ‖P.coeff i‖≤1/8) ∧ ‖P.coeff N‖=1

theorem Lead.keep {P Q : P₂} {N : ℕ} (h : Lead N Q) (hp : Eq8 P Q) : Lead N P := by
  constructor
  · intro i hi hj
    rw [←sub_add_cancel (P.coeff i) (Q.coeff i)]
    exact add_norm_le (hp i) (h.1 i hi hj)
  exact (norm_stays (lt_of_le_of_lt (hp _) (by rw [h.2];norm_num))).trans h.2

theorem Lead.double {P : P₂} {N : ℕ} (h : Lead N P) :
    Lead (2*N) (expand K₂ 2 P) := by
  constructor
  · intro i hi hj
    rw [coeff_expand (by norm_num : 0<2)]
    split
    · exact h.1 _ (by omega) (by omega)
    simp
  rw [coeff_expand_mul' (by norm_num : 0<2)]
  exact h.2

theorem diag_square {P : P₂} {N : ℕ} (hp : Ball P) (h : Lead (2*N) (pair P))
    {j : ℕ} (hj : 0<j) (hn : j<N) : ‖P.coeff j‖^2 ≤ 1/2 := by
  have ht := sub_norm_le ((h.1 (2*j) (by omega) (by omega)).trans
    (by norm_num : (1:ℝ)/8≤1/2)) (pair_diag hp j)
  rw [sub_sub_cancel,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow] at ht
  exact ht

theorem leading_square {P : P₂} {N : ℕ} (hp : Ball P) (h : Lead (2*N) (pair P)) :
    ‖P.coeff N‖=1 := by
  have ht := pair_diag hp N
  rw [norm_sub_rev] at ht
  have hr := (norm_stays (lt_of_le_of_lt ht (by rw [h.2];norm_num))).trans h.2
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow] at hr
  nlinarith [norm_nonneg (P.coeff N)]

theorem diag_exact {P : P₂} {N : ℕ} (hp : Ball P) (hc : P.coeff 0=1)
    (h : Lead (2*N) (pair P)) {j : ℕ} (hj : 0<j) (hn : 2*j≤N) :
    ‖(-1:K₂)^j*P.coeff j^2 + 2*P.coeff (2*j)‖≤1/4 := by
  have hu : ‖(∑ i∈Finset.range j, cross P j i)-P.coeff (2*j)‖≤1/2 := by
    have hx := Finset.sum_erase_eq_sub (f:=cross P j) (Finset.mem_range.mpr hj)
    rw [show cross P j 0=P.coeff (2*j) by simp [cross,hc]] at hx
    rw [←hx]
    apply ultra _ _ (by norm_num)
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hi
    rw [Finset.mem_range] at h₂
    rw [cross_norm]
    nlinarith [diag_square hp h (j:=i) (by omega) (by omega),
      diag_square hp h (j:=2*j-i) (by omega) (by omega),
      sq_nonneg (‖P.coeff i‖-‖P.coeff (2*j-i)‖)]
  have ht := h.1 (2*j) (by omega) (by omega)
  rw [pair_coeff] at ht
  have he (a b c : K₂) : a+2*b=a+2*c-2*(c-b) := by ring
  rw [he _ _ (∑ i∈Finset.range j, cross P j i)]
  apply sub_norm_le (ht.trans (by norm_num))
  rw [norm_mul,two_norm]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤1/2)).trans (by norm_num)
  
theorem extract {P : P₂} {n : ℕ} (hp : Ball P) (hc : P.coeff 0=1)
    (h : Lead (2*2^n) (pair P)) :
    1/2 < ‖P.coeff 1‖ := by
  have hf (j : ℕ) (hj : 0<j) (k : ℕ) (he : 2^k*j=2^n) : 1/2<‖P.coeff j‖ := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero,one_mul] at he
      rw [he,leading_square hp h];norm_num
    | succ k ih =>
      rw [pow_succ,mul_assoc] at he
      have hn : 2*j≤2^n := by rw [←he]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have hl := ih (2*j) (by omega) he
      have ht := diag_exact hp hc h hj hn
      by_contra! hg
      have hs : ‖(-1:K₂)^j*P.coeff j^2‖ ≤ 1/4 := by
        rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow]
        nlinarith [norm_nonneg (P.coeff j)]
      have hk := sub_norm_le ht hs
      rw [add_sub_cancel_left,norm_mul,two_norm] at hk
      linarith
  exact hf 1 (by decide) n (mul_one _)

end DotsCurve.Center.Receiver.CM.Tate.Half
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.extract
end

/-! Both signs of each dyadic unit are retained. The digit fibre has
exactly two elements, so the elementary factor does not depend on a
choice of lift. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Half
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
open Polynomial IsUltrametricDist
local notation "K₂" => ℂ_[2]
local notation "P₂" => Polynomial K₂

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
    (B : Reps A N q) (a : ClassGroup A → ℤ_[2])

theorem flip_half (n : ℕ) : Dyadic.digit (n+1) (flip (n+1)) = (2:M (n+1))^n := by
  let t := Dyadic.digit (n+1) (flip (n+1))
  have hn : t≠0 := flip_digit (by omega)
  have hd : t+t=0 := by
    dsimp only [t]
    rw [←digit_mul,flip_sq]
    exact (digit_kernel _ _).mpr (.inl rfl)
  have ht : 0<t.val := by
    exact Nat.pos_of_ne_zero (fun h => hn ((ZMod.val_eq_zero t).mp h))
  have hk : 2^(n+1) ∣ t.val+t.val :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add,ZMod.natCast_zmod_val,hd])
  obtain ⟨k,hk⟩ := hk
  have hb : k=1 := by
    have h₁ : k≠0 := by intro h;rw [h,mul_zero] at hk;omega
    have h₂ : k<2 := by
      by_contra! h
      nlinarith [t.val_lt, Nat.mul_le_mul_left (2^(n+1)) h]
    omega
  rw [hb,mul_one] at hk
  have hp : (2:ℕ)^(n+1)=2^n*2 := pow_succ _ _
  have he : t.val=2^n := by omega
  change t=_
  rw [← ZMod.natCast_zmod_val t,he,Nat.cast_pow,Nat.cast_ofNat]

def lifts (n j : ℕ) : ClassGroup A → ℤ_[2]ˣ :=
  (lift_digits (n:=n) a (j:M n)).choose

theorem lifted (n j : ℕ) (c : ClassGroup A) :
    red n (log4 (lifts a n j c)) = red n (a c) - (j:M n) :=
  (lift_digits (n:=n) a (j:M n)).choose_spec c

theorem down (n j : ℕ) (c : ClassGroup A) :
    red n (log4 (lifts a (n+1) j c)) = red n (a c) - (j:M n) := by
  have h := congrArg (ZMod.castHom (pow_dvd_pow 2 (show n≤n+1 by omega)) (M n))
    (lifted a (n+1) j c)
  rw [red_compat (Nat.le_succ n),map_sub,red_compat (Nat.le_succ n),map_natCast] at h
  exact h

def tooth (σ : ℂ →+* K₂) (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :=
  atom (ray S o B σ n c u)*atom (ray S o B σ n c (-u))

def cell (σ : ℂ →+* K₂) (n j : ℕ) : P₂ :=
  ∏ c, tooth S o B σ n c (lifts a n j c)

def semi (σ : ℂ →+* K₂) (n : ℕ) : P₂ :=
  ∏ j ∈ Finset.range (2^n), cell S o B a σ (n+1) j

theorem tooth_free (σ : ℂ →+* K₂) {n : ℕ} (c : ClassGroup A) {u v : ℤ_[2]ˣ}
    (h : red n (log4 u)=red n (log4 v)) :
    tooth S o B σ n c u=tooth S o B σ n c v := by
  have hh {u v : ℤ_[2]ˣ} (ht : red (n+2) u=red (n+2) v) :
      tooth S o B σ n c u=tooth S o B σ n c v := by
    have ht' : red (n+2) (↑(-u):ℤ_[2]) = red (n+2) (↑(-v):ℤ_[2]) := by
      change red (n+2) (-(u:ℤ_[2])) = red (n+2) (-(v:ℤ_[2]))
      rw [map_neg,map_neg,ht]
    simp only [tooth,ray,by_residue S o _ _ ht,by_residue S o _ _ ht']
  rw [←digit_red,←digit_red,digit_fibre] at h
  rcases h with h|h
  · exact hh (congrArg Units.val h)
  have hk : red (n+2) u=red (n+2) (↑(-v):ℤ_[2]) := by
    change red (n+2) u=red (n+2) (-(v:ℤ_[2]))
    rw [map_neg];exact congrArg Units.val h
  rw [hh hk,tooth,tooth,neg_neg,mul_comm]

theorem tooth_zero (σ : ℂ →+* K₂) (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    (tooth S o B σ n c u).coeff 0=1 := by simp [tooth,coeff_mul,atom_zero]
    
theorem semi_coeff (σ : ℂ →+* K₂) (n : ℕ) :
    (semi S o B a σ n).coeff 0=1 ∧
    (semi S o B a σ n).coeff 1=
      -∑ j∈Finset.range (2^n),
        groupAt (n:=n+1) a (etaSum S o B (eisLog σ)) (j:M (n+1)) := by
  have hc (j : ℕ) := two_coeff Finset.univ
    (fun c => tooth S o B σ (n+1) c (lifts a (n+1) j c))
    (fun c => tooth_zero S o B σ _ _ _)
  have hs := two_coeff (Finset.range (2^n))
    (cell S o B a σ (n+1)) (fun j => (hc j).1)
  refine ⟨hs.1, ?_⟩
  rw [semi,hs.2,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cell,(hc j).2,group_opposite S o B σ a _ _ (lifted a _ _),
    foldRay,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [tooth,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,atom_zero,atom_succ,add_comm]

variable [Ring.HasFiniteQuotients A] [Fact p.Prime] (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hd hm

theorem opposite_ray (σ : ℂ →+* K₂) (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    ray S o B σ n c ((shift_unit (u:=1) isUnit_one n).unit*u) = -ray S o B σ n c u := by
  have ht : red (n+2) ((shift_unit (u:=1) isUnit_one n).unit*u:ℤ_[2]ˣ) =
      red (n+2) ((u:ℤ_[2])+2^(n+1)) := by
    rw [Units.val_mul,map_mul]
    exact congrArg Units.val (flip_spec n u)
  rw [ray,ray,by_residue S o _ _ ht]
  exact eq_neg_of_add_eq_zero_right (eisLog_cancel σ _ _
    (table_pair S o hd hm _ ((B.hN c).smaller hd) (n+1) u))

theorem cell_neg (σ : ℂ →+* K₂) (n j : ℕ) :
    cell S o B a σ (n+1) (2^n+j)=(cell S o B a σ (n+1) j).comp (-X) := by
  rw [cell,cell,prod_comp]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  let u := lifts a (n+1) j c
  let t := (shift_unit (u:=1) isUnit_one (n+1)).unit
  have he : red (n+1) (log4 t) = (2:M (n+1))^n := by
    rw [←digit_red];exact flip_half n
  have hm₂ : (2:M (n+1))^n+(2:M (n+1))^n = 0 := by
    rw [←two_mul,←pow_succ']
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^(n+1)))
  have hx : red (n+1) (log4 (lifts a (n+1) (2^n+j) c)) =
      red (n+1) (log4 (t*u)) := by
    dsimp only [u]
    rw [lifted,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,log4_mul,map_add,he,lifted]
    linear_combination -hm₂
  rw [tooth_free S o B σ c hx,tooth,tooth,mul_comp,atom_comp,atom_comp,
    ←mul_neg,opposite_ray S o B hd hm,opposite_ray S o B hd hm]

theorem assemble (σ : ℂ →+* K₂) (n : ℕ) :
    (∏ j∈Finset.range (2^(n+1)),cell S o B a σ (n+1) j) =
      pair (semi S o B a σ n) := by
  rw [pow_succ',two_mul,Finset.prod_range_add,pair,semi,prod_comp,mul_comm]
  simp_rw [cell_neg S o B a hd hm]

end DotsCurve.Center.Receiver.CM.Tate.Half
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.assemble
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.semi_coeff
end


/-! The actual CM values satisfy the elementary polynomial test, so
the sum of one half of the cyclic orbit survives modulo the ideal (2).
The centres a(c) are free throughout. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Half
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
open Polynomial IsUltrametricDist
local notation "K₂" => ℂ_[2]
local notation "P₂" => Polynomial K₂

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
    (B : Reps A N q) (a : ClassGroup A → ℤ_[2])

theorem Ball.double {P : P₂} (h : Ball P) : Ball (expand K₂ 2 P) := by
  intro n
  rw [coeff_expand (by norm_num : 0<2)]
  split
  · exact h _
  simp

theorem Ball.pair {P : P₂} (h : Ball P) : Ball (pair P) := by
  refine Ball.mul (P:=P.comp (-X)) ?_ h
  intro j
  rw [neg_coeff,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact h _

theorem ballProd {ι : Type} (t : Finset ι) (g : ι → P₂)
    (h : ∀ i, Ball (g i)) : Ball (∏ i∈t,g i) :=
  (prod_eq8 t g g h h (fun _ => Eq8.refl _)).1
  
theorem pairProd {ι : Type} (t : Finset ι) (g : ι → P₂) :
    pair (∏ i∈t,g i) = ∏ i∈t,pair (g i) := by
  simp only [pair,prod_comp,Finset.prod_mul_distrib]

theorem atom_step {x y : K₂} (h : C8 (x^2) y) :
    Eq8 (pair (atom x)) (expand K₂ 2 (atom y)) := by
  rw [pair,atom_pair];exact (atom_eq8 h).expand2

variable [Ring.HasFiniteQuotients A] [Fact p.Prime] (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hd hm hσ

theorem tooth_ball (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    Ball (tooth S o B σ n c u) :=
  (atom_ball (ray_norm S o hσ B hd hm _ _ _)).mul
    (atom_ball (ray_norm S o hσ B hd hm _ _ _))

theorem tooth_step (n : ℕ) (c : ClassGroup A) (u : ℤ_[2]ˣ) :
    Eq8 (pair (tooth S o B σ (n+1) c u)) (expand K₂ 2 (tooth S o B σ n c u)) := by
  have he (P Q : P₂) : pair (P*Q)=pair P * pair Q := by
    simp only [pair,mul_comp];ring
  rw [tooth,tooth,he,map_mul]
  exact Eq8.mul
    (atom_step (log_square S o hσ hd hm _ ((B.hN c).smaller hd) u.isUnit (n+1)))
    (atom_step (log_square S o hσ hd hm _ ((B.hN c).smaller hd) (-u).isUnit (n+1)))
    (atom_ball (ray_norm S o hσ B hd hm _ _ _)).pair
    (atom_ball (ray_norm S o hσ B hd hm _ _ _)).double

theorem cell_ball (n j : ℕ) : Ball (cell S o B a σ n j) :=
  ballProd _ _ (fun c => tooth_ball S o hσ B hd hm _ _ _)

theorem cell_step (n j : ℕ) :
    Eq8 (pair (cell S o B a σ (n+1) j)) (expand K₂ 2 (cell S o B a σ n j)) := by
  rw [cell,cell,pairProd,map_prod]
  refine (prod_eq8 _ _ _ (fun _ => (tooth_ball S o hσ B hd hm _ _ _).pair)
    (fun _ => (tooth_ball S o hσ B hd hm _ _ _).double) ?_).2.2
  intro c
  rw [← tooth_free S o B σ c ((down a n j c).trans (lifted a n j c).symm)]
  exact tooth_step S o hσ B hd hm _ _ _

theorem semi_step (n : ℕ) :
    Eq8 (pair (semi S o B a σ n))
      (expand K₂ 2 (∏ j∈Finset.range (2^n),cell S o B a σ n j)) := by
  rw [semi,pairProd,map_prod]
  exact (prod_eq8 _ _ _ (fun _ => (cell_ball S o hσ B a hd hm _ _).pair)
    (fun _ => (cell_ball S o hσ B a hd hm _ _).double) (cell_step S o hσ B a hd hm n)).2.2

include hu

theorem bottom (x : ClassGroup A → ℤ_[2]ˣ) :
    Lead 1 (∏ c, atom (ray S o B σ 0 c (x c)^2)) := by
  have h := sum_square Finset.univ (fun c => ray S o B σ 0 c (x c))
    (fun c => ray S o B σ 0 c (x c)^2)
    (fun c => ray_norm S o hσ B hd hm 0 c _)
    (fun c => by simp [C8])
  have ht := initial_unit S o hσ B hd hm hu x
  rw [norm_sub_rev] at h
  have hv := norm_stays (lt_of_le_of_lt h (by rw [norm_pow,ht];norm_num))
  refine ⟨fun i hi hj => False.elim (by omega),?_⟩
  rw [(two_coeff Finset.univ (fun c => atom (ray S o B σ 0 c (x c)^2))
    (fun _ => atom_zero _)).2]
  have hw (u : K₂) : (atom u).coeff 1= -u := by simpa using atom_succ u 0
  simp_rw [hw]
  rw [Finset.sum_neg_distrib,norm_neg,hv,norm_pow,ht,one_pow]

theorem cell_first (j : ℕ) : Lead 2 (cell S o B a σ 0 j) := by
  have h := (bottom S o hσ B hd hm hu (lifts a 0 j)).double
  rw [map_prod,Nat.mul_one] at h
  suffices (cell S o B a σ 0 j) =
      ∏ c, expand K₂ 2 (atom (ray S o B σ 0 c (lifts a 0 j c)^2)) by rwa [this]
  unfold cell
  refine Finset.prod_congr rfl (fun c _ => ?_)
  have hx := delta_zero S o B hd hm σ c (lifts a 0 j c)
  rw [deltaRay] at hx
  have he : ray S o B σ 0 c (-lifts a 0 j c) = -ray S o B σ 0 c (lifts a 0 j c) := by
    linear_combination -hx
  rw [tooth,he,←atom_pair,atom_comp,mul_comm]

theorem actual_lead (n : ℕ) :
    Lead (2*2^(n+1)) (pair (semi S o B a σ n)) := by
  induction n with
  | zero =>
    apply Lead.keep _ (semi_step S o hσ B a hd hm 0)
    simpa using (cell_first S o hσ B a hd hm hu 0).double
  | succ n ih =>
    apply Lead.keep _ (semi_step S o hσ B a hd hm (n+1))
    rw [assemble S o B a hd hm]
    rw [pow_succ' 2 (n+1)]
    exact ih.double

theorem half_unit (n : ℕ) :
    1/2<‖∑ j∈Finset.range (2^n),
        groupAt (n:=n+1) a (etaSum S o B (eisLog σ)) (j:M (n+1))‖ := by
  have hc := semi_coeff S o B a σ n
  have ht := extract (P:=semi S o B a σ n)
    (ballProd _ _ (fun _ => cell_ball S o hσ B a hd hm _ _)) hc.1
    (actual_lead S o hσ B a hd hm hu n)
  rwa [hc.2,norm_neg] at ht

end DotsCurve.Center.Receiver.CM.Tate.Half
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.actual_lead
#print axioms DotsCurve.Center.Receiver.CM.Tate.Half.half_unit
end

/-! On a finite cyclic 2-group the order of Delta measures the entire
length of the translate orbit modulo 2. A prime Euler factor drops this
length by 2^(valuation + 1), with equality, until it reaches zero. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {n : ℕ}

def Close (F G : M n → K₂) := ∀ t, ‖F t-G t‖≤1/2
def Small (G : M n → K₂) := ∀ t, ‖G t‖≤1/2
def iterGap (i : ℕ) (F : M n → K₂) := (alt 1)^[i] F
def running (k : ℕ) (F : M n → K₂) (t : M n) := ∑ j ∈ Finset.range k, F (t+j)
def Cut (G : M n → K₂) (offset bound : ℕ) :=
  ∀ i : ℕ, Small (iterGap i G) ↔ bound ≤ i+offset

variable {F G H : M n → K₂}

theorem Close.refl (F : M n → K₂) : Close F F := fun t => by simp

theorem Close.trans (h : Close F G) (k : Close G H) : Close F H := by
  intro t
  rw [← sub_add_sub_cancel (F t) (G t) (H t)]
  exact add_norm_le (h t) (k t)

theorem Close.symm (h : Close F G) : Close G F := fun t => by rw [norm_sub_rev];exact h t

theorem Close.small (h : Close F G) : Small F ↔ Small G := by
  have hk {F G : M n → K₂} (h : Close F G) (g : Small G) : Small F := fun t => by
    rw [←sub_add_cancel (F t) (G t)]
    exact add_norm_le (h t) (g t)
  exact ⟨hk h.symm,hk h⟩

theorem Close.shift (h : Close F G) (t : M n) : Close (alt t F) (alt t G) := by
  intro x
  rw [alt,alt,show ∀ a b c d : K₂, a-b-(c-d)=a-c-(b-d) by (intros;ring)]
  exact sub_norm_le (h _) (h _)

theorem diff_zero (F : M n → K₂) : iterGap 0 F=F := rfl
theorem diff_succ (i : ℕ) (F : M n → K₂) : iterGap (i+1) F=alt 1 (iterGap i F) :=
  Function.iterate_succ_apply' _ _ _
theorem diff_add (i j : ℕ) (F : M n → K₂) : iterGap (i+j) F=iterGap i (iterGap j F) :=
  Function.iterate_add_apply _ _ _ _

theorem Close.iterate_gap (h : Close F G) (i : ℕ) : Close (iterGap i F) (iterGap i G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [diff_succ,diff_succ];exact ih.shift _

theorem Cut.congr (h : Close F G) {o b : ℕ} (k : Cut F o b) : Cut G o b :=
  fun i => ((h.iterate_gap i).small).symm.trans (k i)

theorem Bdd.iterate_gap (h : Bdd F) (i : ℕ) : Bdd (iterGap i F) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [diff_succ];exact ih.alt _

theorem Small.iterate_gap (h : Small F) (i : ℕ) : Small (iterGap i F) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro t
    rw [diff_succ,alt]
    exact sub_norm_le (ih _) (ih _)

theorem Small.up {i j : ℕ} (h : Small (iterGap i F)) (hi : i≤j) : Small (iterGap j F) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm,diff_add];exact h.iterate_gap k

theorem NearPow (hf : Bdd F) (j : ℕ) : Close (iterGap (2^j) F) (alt (2^j) F) := by
  induction j generalizing F with
  | zero => rw [pow_zero,pow_zero];exact Close.refl _
  | succ j ih =>
    rw [pow_succ',pow_succ',two_mul,diff_add]
    apply (ih (hf.iterate_gap _)).trans
    apply ((ih hf).shift _).trans
    intro t
    simp only [alt,two_mul,add_assoc]
    rw [show ∀ a b c : K₂, a-b-(b-c)-(a-c)=2*(c-b) by (intros;ring),norm_mul,two_norm]
    exact mul_le_of_le_one_right (by norm_num) (sub_norm_le (hf _) (hf _))

theorem NearSum (hf : Bdd F) (j : ℕ) : Close (iterGap (2^j-1) F) (running (2^j) F) := by
  induction j with
  | zero =>
    intro t
    simp [running,diff_zero]
  | succ j ih =>
    have hh : 0<2^j := by positivity
    rw [pow_succ',two_mul,show 2^j+2^j-1=2^j+(2^j-1) by omega,diff_add]
    apply (NearPow (hf.iterate_gap _) j).trans
    apply (ih.shift _).trans
    intro t
    have h : running (2^j+2^j) F t=running (2^j) F t+running (2^j) F (t+2^j) := by
      simp only [running,Finset.sum_range_add,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_assoc]
    rw [alt,h,show ∀ a b : K₂, a-b-(b+a)= -(2*b) by (intros;ring),norm_neg,norm_mul,two_norm]
    exact mul_le_of_le_one_right (by norm_num) (sum_norm_le _ _ (fun _ => hf _))

theorem cut_raw {j : ℕ} (hf : Bdd F) (hp : PeriodAt F (2^j))
    (hu : 1/2<‖running (2^j) F 0‖) : Cut F 0 (2^j) := by
  have hs : Small (iterGap (2^j) F) := (NearPow hf j).small.mpr hp
  intro i
  rw [Nat.add_zero]
  refine ⟨fun h => ?_,hs.up⟩
  by_contra! hlt
  exact not_le.mpr hu ((NearSum hf j).small.mp (h.up (by omega)) 0)

theorem diff_step (i : ℕ) (b : M n) (r : ℕ) (F : M n → K₂) :
    iterGap i (stepAt b r F)=stepAt b r (iterGap i F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [diff_succ,ih,diff_succ]
    funext x
    simp only [stepAt,alt,show ∀ z : M n, z+1-b=z-b+1 by (intro z;ring)]
    ring

theorem cut_local {j k : ℕ} {b : ℤ_[2]} {r : ℕ} (hb : b≠0) (hr : Odd r)
    (hf : Bdd F) (hc : Cut F j k) :
    Cut (stepAt (red n b) r F) (2^(b.valuation+1)+j) k := by
  intro i
  rw [diff_step,Small,local_period (hf.iterate_gap _) hr hb,map_pow,map_ofNat]
  have h : Small (iterGap (2^(b.valuation+1)+i) F) ↔
      PeriodAt (iterGap i F) (2^(b.valuation+1)) := by
    rw [diff_add];exact (NearPow (hf.iterate_gap _) _).small
  rw [←h,hc _]
  omega

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.cut_raw
#print axioms DotsCurve.Center.Receiver.CM.Tate.cut_local
end

/-! Exact tame depletion of the two-sign CM table.  The loss is
independent of the ordering of the primes, including multiplicities. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {n : ℕ}

def ReverseSign (G : M (n+1) → K₂) := ∀ j, G (j+2^n) = -G j

theorem ReverseSign.period {G : M (n+1) → K₂} (h : ReverseSign G) (hb : Bdd G) :
    PeriodAt G (2^n) := by
  intro t
  rw [h t,show -G t-G t= -(2*G t) by ring,norm_neg,norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (hb t)

theorem ReverseSign.stepped {G : M (n+1) → K₂} (h : ReverseSign G) (r : ℕ)
    (b : M (n+1)) : ReverseSign (stepAt b r G) := by
  intro t
  simp only [stepAt,show ∀ t : M (n+1), t+2^n-b=t-b+2^n by (intro t;ring), h _]
  ring

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
variable (a : ClassGroup A → ℤ_[2])

theorem group_pull {b : ℤ_[2]} {σ : Disk A n ≃ Disk A n}
    (hs : ∀ d, coord a (σ d)=coord a d + red n b)
    (G : Disk A n → K₂) (j : M n) :
    groupAt a (pull σ G) j = groupAt a G (j-red n b) := by
  unfold groupAt pull
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Function.comp_apply,Equiv.symm_apply_apply,hs,eq_sub_iff_add_eq]

theorem group_step {b : ℤ_[2]} {σ : Disk A n ≃ Disk A n}
    (hs : ∀ d, coord a (σ d)=coord a d + red n b)
    (G : Disk A n → K₂) (r : ℕ) :
    groupAt a (step σ (eisA K₂ r) (eisB K₂ r) G) =
    stepAt (red n b) r (groupAt a G) := by
  funext j
  rw [stepAt,←group_pull a hs G j,←group_pull a hs G (j-red n b),←group_pull a hs (pull σ G) j]
  unfold groupAt step
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : coord a d=j <;> simp [h]

def charge (b : ℕ → ℤ_[2]) (rs : List ℕ) : ℕ := (rs.map fun r => 2^((b r).valuation+1)).sum

theorem depletion {b : ℕ → ℤ_[2]} {σ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    {G : Disk A (n+1) → K₂} (hc : Cut (groupAt a G) 0 (2^n))
    (hf : Bdd (groupAt a G)) (hp : ReverseSign (groupAt a G))
    (rs : List ℕ) (hr : ∀ r∈rs, Odd r ∧ b r ≠ 0 ∧
      ∀ d, coord a (σ r d) = coord a d + red (n+1) (b r)) :
    let H := groupAt a (sieve σ (eisA K₂) (eisB K₂) G rs)
    Cut H (charge b rs) (2^n) ∧ Bdd H ∧ ReverseSign H := by
  induction rs with
  | nil => exact ⟨hc,hf,hp⟩
  | cons r rs ih =>
    obtain ⟨ho,hb,hs⟩ := hr r List.mem_cons_self
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun t ht => hr _ (List.mem_cons_of_mem _ ht))
    have he : groupAt a (sieve σ (eisA K₂) (eisB K₂) G (r::rs)) =
        stepAt (red (n+1) (b r)) r (groupAt a (sieve σ (eisA K₂) (eisB K₂) G rs)) :=
      group_step a hs _ r
    simp only [he,show charge b (r::rs)=2^((b r).valuation+1)+charge b rs by simp [charge]]
    exact ⟨cut_local hb ho h₂ h₁,h₂.stepAt ho _,h₃.stepped r _⟩

variable [CharZero A] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q)
variable [Ring.HasFiniteQuotients A] [Fact p.Prime] (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hd hm

theorem raw_reverse (σ : ℂ →+* K₂) (n : ℕ) :
    ReverseSign (groupAt (n:=n+1) a (etaSum S o B (eisLog σ))) := by
  intro j
  obtain ⟨x,hx⟩ := lift_digits a j
  let t := (shift_unit (u:=1) isUnit_one (n+1)).unit
  have he : red (n+1) (log4 t) = (2:M (n+1))^n := by
    rw [←digit_red];exact Half.flip_half n
  have hm₂ : (2:M (n+1))^n+(2:M (n+1))^n = 0 := by
    rw [←two_mul,←pow_succ']
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^(n+1)))
  have hs (c) : red (n+1) (log4 (t*x c)) = red (n+1) (a c) - (j+2^n) := by
    rw [log4_mul,map_add,he,hx]
    linear_combination hm₂
  rw [group_opposite S o B σ a _ (fun c => t*x c) hs,group_opposite S o B σ a j x hx,
    foldRay,foldRay,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  dsimp only [t]
  rw [←mul_neg,Half.opposite_ray S o B hd hm,Half.opposite_ray S o B hd hm,neg_add]

include hσ

theorem raw_bdd (n : ℕ) :
    Bdd (groupAt (n:=n) a (etaSum S o B (eisLog σ))) := by
  intro j
  obtain ⟨x,hx⟩ := lift_digits a j
  rw [group_opposite S o B σ a _ _ hx,foldRay]
  exact sum_norm_le _ _ (fun c => add_norm_le
    (ray_norm S o hσ B hd hm _ _ _) (ray_norm S o hσ B hd hm _ _ _))

include hu

theorem exact_cut (n : ℕ) {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r)) :
    let H := groupAt a (sieve τ (eisA K₂) (eisB K₂)
      (etaSum S o B (eisLog σ)) (tame N).toList)
    Cut H (charge b (tame N).toList) (2^n) ∧ Bdd H ∧ ReverseSign H := by
  have h := raw_reverse a S o B hd hm σ n
  have k := raw_bdd a S o hσ B hd hm (n+1)
  refine depletion a (cut_raw k (h.period k) ?_) k h _ ?_
  · simpa only [running,zero_add] using Half.half_unit S o hσ B a hd hm hu n
  intro r hr
  rw [Finset.mem_toList] at hr
  exact ⟨tame_odd hr,hb _ hr,ht _ hr⟩

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.exact_cut
end

/-! A finite primitive test. Compare *half differences*, not the raw
tables modulo 2, where the sign is invisible.  Once this single
comparison holds there is no primitive character hypothesis left. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
local notation "K₂" => ℂ_[2]
variable {n : ℕ}

def oddPart (G : M (n+1) → K₂) (j : M (n+1)) := (G j-G (j+2^n))/2

theorem twoHalf (n : ℕ) : (2:M (n+1))^n+2^n=0 := by
  rw [←two_mul,←pow_succ']
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^(n+1)))

theorem ReverseSign.takeOdd {G : M (n+1) → K₂} (h : ReverseSign G) : oddPart G=G := by
  funext j
  rw [oddPart,h j]
  ring

theorem higher (F : M (n+1) → K₂) (ψ : AddChar (M (n+1)) K₂) (j : M (n+1)) :
    integral ψ (oddPart F) j = (1-ψ (2^n*j))/2*integral ψ F j := by
  have h : (∑ x, ψ (x*j)*F (x+2^n)) = ψ (2^n*j)*integral ψ F j := by
    unfold integral
    rw [← Equiv.sum_comp (Equiv.addRight ((2:M (n+1))^n))
      (fun x => ψ (x*j) * F (x+2^n)),Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    change ψ ((x+2^n)*j)*F (x+2^n+2^n) = _
    rw [add_assoc,twoHalf,add_zero,add_mul,AddChar.map_add_eq_mul]
    ring
  rw [show integral ψ (oddPart F) j =
      (integral ψ F j-(∑ x, ψ (x*j)*F (x+2^n)))/2 by
        simp only [integral,oddPart,←mul_div_assoc,mul_sub,←Finset.sum_div,
          Finset.sum_sub_distrib],h]
  ring

theorem primitive_test (F : M (n+1) → K₂) (h : ¬Small (oddPart F)) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧ ∑ j, θ j * F j ≠ 0 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1))
  obtain ⟨ψ,hψ⟩ : ∃ ψ : AddChar (M (n+1)) K₂, ψ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  obtain ⟨j,hj⟩ : ∃ j, integral ψ (oddPart F) j ≠ 0 := by
    by_contra! h₀
    apply h
    intro t
    rw [←recover_unique ψ hψ (oddPart F),recover]
    simp [h₀]
  rw [higher] at hj
  have hu : IsUnit j := by
    by_contra he
    obtain ⟨c,rfl⟩ : ∃ c : ℕ, (c:M (n+1))=j := ⟨j.val,ZMod.natCast_zmod_val j⟩
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos n),not_not] at he
    obtain ⟨r,rfl⟩ := he
    rw [Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,←pow_succ,
      show (2:M (n+1))^(n+1)=0 by rw [pow_succ',two_mul,twoHalf],
      zero_mul,AddChar.map_zero_eq_one,sub_self,zero_div,zero_mul] at hj
    exact hj rfl
  refine ⟨ψ.mulShift j,?_,?_⟩
  · intro b hb
    rw [AddChar.mulShift_mulShift]
    exact hψ fun he => hb (hu.mul_right_inj.mp (he.trans (mul_zero _).symm))
  · have hk := right_ne_zero_of_mul hj
    simpa only [integral,AddChar.mulShift_apply,mul_comm j] using hk

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
variable (a : ClassGroup A → ℤ_[2])

theorem count_fibre (G : Disk A n → K₂) (θ : AddChar (M n) K₂) :
    ∑ j, θ j * groupAt a G j = trSum θ a G := by
  simp only [groupAt,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [trSum,mul_ite]

theorem hit {G : Disk A (n+1) → K₂} {k : ℕ} {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)} {N : ℕ}
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r))
    {Z : M (n+1) → K₂} (hc : Cut Z k (2^n)) (hk : k < 2^n)
    {u v : ℕ → K₂}
    (he : Close Z (oddPart (groupAt a (sieve τ u v G (tame N).toList)))) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧ trSum θ a G ≠ 0 := by
  have h : ¬Small Z := fun h₀ => hk.not_ge (by simpa using (hc 0).mp h₀)
  obtain ⟨θ,hθ,hj⟩ := primitive_test _ fun h₀ => h (he.small.mpr h₀)
  rw [count_fibre,all_steps θ a _ u v _ (b:=b) (fun r hr => ht _ (Finset.mem_toList.mp hr))] at hj
  exact ⟨θ,hθ,right_ne_zero_of_mul hj⟩

variable [CharZero A] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q)
variable [Ring.HasFiniteQuotients A] [Fact p.Prime] (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hd hm hσ hu

theorem trace_of_compare {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r))
    (hk : charge b (tame N).toList < 2^n)
    (D : Fibre S.e o (n+1)) {u v : ℕ → K₂} (g : PairClass → K₂)
    (he : Close (groupAt a (sieve τ (eisA K₂) (eisB K₂)
        (etaSum S o B (eisLog σ)) (tame N).toList))
      (oddPart (groupAt a (sieve τ u v (g ∘ D.genuine π B) (tame N).toList)))) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧ trSum θ a (g ∘ D.genuine π B) ≠ 0 :=
  hit a ht (exact_cut a S o hσ B hd hm hu n hb ht).1 hk he

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.primitive_test
#print axioms DotsCurve.Center.Receiver.CM.Tate.trace_of_compare
end