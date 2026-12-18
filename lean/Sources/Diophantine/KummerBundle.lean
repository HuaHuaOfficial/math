import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/- BEGIN checksummed source: DotsKummerMotion.lean -/

/-! Red20a. Finite Kummer identities on a genuine orbit, rather than
assuming that the formal division polynomials compute multiplication.
All assertions are simultaneous for the whole integer range. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F}

def xc (P : W.Point) : F := P.xRep 0

def den (W : Affine F) (x : F) : F := 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆
def num (W : Affine F) (x : F) : F := x^4-W.b₄*x^2-2*W.b₆*x-W.b₈
def mid (W : Affine F) (x y : F) : F :=
  2*(x+y)*(x*y)+W.b₂*(x*y)+W.b₄*(x+y)+W.b₆
def low (W : Affine F) (x y : F) : F :=
  (x*y)^2-W.b₄*(x*y)-W.b₆*(x+y)-W.b₈

def tri (W : Affine F) (x y z : F) : F := (x-y)^2*z^2 - mid W x y*z + low W x y

theorem symmetric (W : Affine F) (x y z : F) :
    tri W x y z = tri W y z x := by
  unfold tri mid low
  ring

theorem flat (W : Affine F) (x y : F) :
    tri W x y y = num W y - den W y*x := by
  unfold tri mid low num den
  ring

private theorem real_pair {P Q : W.Point} (hp : P≠0) (hq : Q≠0) :
    sym2x P Q = ![xc P * xc Q, xc P + xc Q, 1] := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some x' y' h' => exact sym2x_some_some h h'

private theorem real_one {P : W.Point} (hp : P≠0) :
    sym2x P 0 = ![xc P,1,0] := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h => exact sym2x_some_zero h

private theorem dup {P : W.Point} (hp : P≠0) (ht : P+P≠0) :
    ∃ d : F, d≠0 ∧ d^2=den W (xc P) ∧ d^2 * xc (P+P)=num W (xc P) := by
  obtain ⟨t,ht₀,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x P P
  rw [sub_self,real_one ht] at h
  cases P with
  | zero => exact (hp rfl).elim
  | some x y he =>
    rw [addSubMap_sym2x_some_self he] at h
    have h₀ : t * xc (some x y he + some x y he) = num W x := congrFun h 0
    have h₁ : t * 1 = den W x := congrFun h 1
    rw [mul_one] at h₁
    let d := 2*y + W.a₁*x + W.a₃
    have hd : d^2=t := by
      rw [h₁]
      dsimp [d,den,b₂,b₄,b₆]
      linear_combination 4 * ((W.equation_iff x y).mp he.1)
    exact ⟨d,fun h' => ht₀ (by rw [←hd,h'];ring),hd.trans h₁,by rw [hd];exact h₀⟩

private theorem pair {P Q : W.Point} (hp : P≠0) (hq : Q≠0) (ha : P+Q≠0) (hb : P-Q≠0) :
    xc P≠xc Q ∧
    (xc P-xc Q)^2*(xc (P+Q)*xc (P-Q))=low W (xc P) (xc Q) ∧
    (xc P-xc Q)^2*(xc (P+Q)+xc (P-Q))=mid W (xc P) (xc Q) := by
  obtain ⟨t,ht,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  rw [real_pair ha hb] at h
  cases P with
  | zero => exact (hp rfl).elim
  | some x y he =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b hf =>
      rw [addSubMap_sym2x_some_some he hf] at h
      have heq : t * 1 = (x-a)^2 := congrFun h 2
      rw [mul_one] at heq
      subst t
      refine ⟨?_,congrFun h 0,congrFun h 1⟩
      change x≠a
      exact fun hh => ht (by rw [hh];ring)

structure Chain (W : Affine F) (N : ℕ) (u : ℕ → F) (d : F) : Prop where
  size : 2≤N
  nz : d≠0
  sq : d^2=den W (u 1)
  twice : d^2*u 2=num W (u 1)
  add : ∀ m r : ℕ, 0<r → r<m → m+r≤N →
    u m≠u r ∧ (u m-u r)^2*(u (m+r)*u (m-r))=low W (u m) (u r) ∧
      (u m-u r)^2*(u (m+r)+u (m-r))=mid W (u m) (u r)

def orbit (P : W.Point) (i : ℕ) : F := xc (i • P)

theorem chain_of_orbit {N : ℕ} {P : W.Point} (hN : 2≤N)
    (h : ∀ i : ℕ, 0 < i → i ≤ N → i • P ≠ 0) :
    ∃ d, Chain W N (orbit P) d := by
  have hp : P≠0 := by simpa only [one_smul] using h 1 (by decide) (by omega)
  have ht : P+P≠0 := by simpa only [two_nsmul] using h 2 (by decide) hN
  obtain ⟨d,h₀,h₁,h₂⟩ := dup hp ht
  refine ⟨d,hN,h₀,by simpa only [orbit,one_smul] using h₁,
    by simpa only [orbit,one_smul,two_nsmul] using h₂,?_⟩
  intro m r hr hmr hn
  have hd : m • P-r • P=(m-r) • P := by
    apply sub_eq_iff_eq_add.mpr
    rw [←add_nsmul,Nat.sub_add_cancel hmr.le]
  have hh := pair (h m (by omega) (by omega)) (h r hr (by omega))
    (by rw [←add_nsmul];exact h _ (by omega) hn)
    (by rw [hd];exact h _ (by omega) (by omega))
  rw [hd,←add_nsmul] at hh
  exact hh

namespace Chain
variable {N : ℕ} {u : ℕ → F} {d : F} (h : Chain W N u d)
include h

theorem identity (m r : ℕ) (hr : 0<r) (hm : r<m) (hn : m+r≤N) (z : F) :
    (z-u (m+r))*(z-u (m-r))*(u m-u r)^2 = tri W (u m) (u r) z := by
  obtain ⟨_,hu,hv⟩ := h.add m r hr hm hn
  rw [tri,←hu,←hv]
  ring

theorem distance (m : ℕ) (hm : 2≤m) (hn : m<N) : u 1 ≠ u m :=
  (h.add m 1 (by decide) (by omega) hn).1.symm

end Chain
end DotsDivision
#print axioms DotsDivision.chain_of_orbit

end

/- BEGIN checksummed source: DotsKummerWard.lean -/

/-! Red20b. Ward's identity directly from a finite orbit.
No undefined affine coordinate at a multiple equal to zero is used. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve
variable {F : Type*} [Field F] {W : Affine F} {N : ℕ} {u : ℕ → F} {d : F}

private def start (u : ℕ → F) (d : F) : ℕ → F × F
  | 0 => (1,d)
  | n+1 =>
    let p := start u d n
    (p.2,(u 1-u (n+2))*p.2^2/p.1)

def V (u : ℕ → F) (d : F) (n : ℕ) : F := (start u d (n-1)).1
@[simp] theorem V_one : V u d 1=1 := rfl
@[simp] theorem V_two : V u d 2=d := rfl

private theorem next_value (i : ℕ) (hi : 2 ≤ i) :
    V u d (i+1)=(u 1-u i)*V u d i^2/V u d (i-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  rfl

namespace Chain
variable (h : Chain W N u d)
include h

theorem exists_V (i : ℕ) (hi : 0 < i) (hn : i ≤ N) : V u d i≠0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi₁ : i=1
    · rw [hi₁,V_one];exact one_ne_zero
    by_cases hi₂ : i=2
    · rw [hi₂,V_two];exact h.nz
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    rw [next_value j (by omega)]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h.distance j (by omega) hn))
      (pow_ne_zero 2 (ih j (by omega) (by omega) (by omega))))
      (ih (j-1) (by omega) (by omega) (by omega))

theorem recoil (i : ℕ) (hi : 2 ≤ i) (hn : i ≤ N) :
    V u d (i+1)*V u d (i-1)=(u 1-u i)*V u d i^2 := by
  rw [next_value i hi,div_mul_cancel₀ _ (h.exists_V (i-1) (by omega) (by omega))]

def e (u : ℕ → F) (d : F) (m i : ℕ) := V u d (m+i) * V u d (m-i)

private theorem junction (m i : ℕ) (hi : 0 < i) (hm : i+1 < m) (hn : m+i ≤ N) :
    e u d m (i+1) * e u d m (i-1) =
      (u 1-u (m+i))*(u 1-u (m-i))*e u d m i^2 := by
  have hp := h.recoil (m+i) (by omega) (by omega)
  have hl := h.recoil (m-i) (by omega) (by omega)
  unfold e
  rw [show m+(i+1)=m+i+1 by omega,show m-(i+1)=m-i-1 by omega,
    show m+(i-1)=m+i-1 by omega,show m-(i-1)=m-i+1 by omega]
  calc
    _ = (V u d (m+i+1)*V u d (m+i-1))*(V u d (m-i+1)*V u d (m-i-1)) := by ring
    _ = _ := by rw [hp,hl]; ring

theorem ward (m i : ℕ) (hi : 0 < i) (hm : i < m) (hn : m+i ≤ N+1) :
    e u d m i = (u i-u m) * V u d i^2 * V u d m^2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi₁ : i=1
    · subst i;rw [e,h.recoil m (by omega) (by omega),V_one,one_pow,mul_one]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have hj : 0 < j := by omega
    have aux := h.junction m j hj hm (by omega)
    have hp := ih j (by omega) hj (by omega) (by omega)
    rw [hp] at aux
    have hne : e u d m (j-1)≠0 :=
      mul_ne_zero (h.exists_V (m+(j-1)) (by omega) (by omega))
        (h.exists_V (m-(j-1)) (by omega) (by omega))
    apply mul_right_cancel₀ hne
    rw [aux]
    calc
      _ = (u 1-u (m+j))*(u 1-u (m-j))*(u m-u j)^2 *
            (V u d j^2 * V u d m^2)^2 := by ring
      _ = tri W (u m) (u j) (u 1) * (V u d j^2 * V u d m^2)^2 := by
        rw [h.identity m j hj (by omega) (by omega)]
      _ = _ := by
        by_cases hj₁ : j=1
        · subst j
          rw [flat,←h.sq,←h.twice,V_one]
          change _ = (u 2-u m)*V u d 2^2*V u d m^2*(V u d m * V u d m)
          rw [V_two]
          ring
        · rw [symmetric,←h.identity j 1 (by omega) (by omega) (by omega),
            ih (j-1) (by omega) (by omega) (by omega) (by omega)]
          have hstep := h.recoil j (by omega) (by omega)
          calc
            _ = (u (j+1)-u m)*(u (j-1)-u m)*((u 1-u j)*V u d j^2)^2*V u d m^4 := by ring
            _ = _ := by rw [←hstep]; ring

end Chain
end DotsDivision
#print axioms DotsDivision.Chain.ward

end

/- BEGIN checksummed source: DotsKummerDivisor.lean -/

/-! Red20c. The finite orbit and the actual division-polynomial
recursions agree, including the last term which may vanish. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve Polynomial
open scoped Classical
variable {F : Type*} [Field F] {W : Affine F} {N : ℕ} {u : ℕ → F} {d : F}

def D (W : Affine F) (x d : F) (n : ℕ) : F :=
  (W.preΨ' n).eval x * if Even n then d else 1

theorem D_even (W : Affine F) (x d : F) (j : ℕ) :
    D W x d (2*(j+3))*d =
      D W x d (j+2)^2 * D W x d (j+3) * D W x d (j+5) -
      D W x d (j+1) * D W x d (j+3) * D W x d (j+4)^2 := by
  unfold D
  rw [preΨ'_even,ite_eq_left (even_two_mul _)]
  by_cases he : Even j <;>
    simp [Nat.even_add,he,show ¬Even (3:ℕ) by decide,show Even (4:ℕ) by decide,
      show ¬Even (5:ℕ) by decide] <;> ring

theorem D_odd {x : F} (hs : d^2=den W x) (j : ℕ) :
    D W x d (2*(j+2)+1) =
      D W x d (j+4) * D W x d (j+2)^3 -
      D W x d (j+1) * D W x d (j+3)^3 := by
  have hd : W.Ψ₂Sq.eval x = d^2 := by rw [hs]; simp [Ψ₂Sq,den]
  unfold D
  rw [preΨ'_odd,ite_eq_right (Nat.not_even_two_mul_add_one _)]
  by_cases he : Even j <;>
    simp [Nat.even_add,he,show ¬Even (3:ℕ) by decide,show Even (4:ℕ) by decide,hd] <;> ring

namespace Chain
variable (h : Chain W N u d)
include h

theorem odd (m : ℕ) (hm : 2≤m) (hn : 2*m+1≤N+1) :
    V u d (2*m+1)=V u d (m+2)*V u d m^3 - V u d (m-1)*V u d (m+1)^3 := by
  have H := h.ward (m+1) m (by omega) (by omega) (by omega)
  rw [e,show m+1+m=2*m+1 by omega,show m+1-m=1 by omega,V_one,mul_one] at H
  rw [H]
  have hp := h.recoil (m+1) (by omega) (by omega)
  rw [show m+1-1=m by omega] at hp
  linear_combination (V u d (m+1))^2 * (h.recoil m hm (by omega)) - (V u d m)^2 * hp

theorem even (m : ℕ) (hm : 3≤m) (hn : 2*m≤N+1) :
    V u d (2*m)*d=V u d (m-1)^2*V u d m*V u d (m+2) -
      V u d (m-2)*V u d m*V u d (m+1)^2 := by
  have H := h.ward (m+1) (m-1) (by omega) (by omega) (by omega)
  rw [e,show m+1+(m-1)=2*m by omega,show m+1-(m-1)=2 by omega,V_two] at H
  rw [H]
  have hp := h.recoil (m+1) (by omega) (by omega)
  have hl := h.recoil (m-1) (by omega) (by omega)
  rw [show m+1-1=m by omega] at hp
  rw [show m-1+1=m by omega] at hl
  linear_combination (V u d (m+1))^2 * hl - (V u d (m-1))^2 * hp

theorem three : V u d 3 = (u 1-u 2)*d^2 := by
  have hv := h.recoil 2 (by decide) h.size
  simpa only [V_one,V_two,mul_one,show 2-1=1 by rfl] using hv

theorem D_three : V u d 3 = D W (u 1) d 3 := by
  rw [h.three,D,preΨ'_three,ite_eq_right (by decide),mul_one]
  have ht := h.twice
  have hs := h.sq
  simp only [num,den] at ht hs
  simp [Ψ₃]
  linear_combination (u 1) * hs - ht

theorem D_four (hn : 3≤N) : V u d 4 = D W (u 1) d 4 := by
  apply mul_right_cancel₀ h.nz
  have hv := h.recoil 3 (by decide) hn
  have hu := (h.add 2 1 (by decide) (by decide) hn).2.2
  change (u 2-u 1)^2*(u 3+u 1)=mid W (u 2) (u 1) at hu
  change V u d 4 * V u d 2 = (u 1-u 3) * V u d 3^2 at hv
  rw [V_two,h.three] at hv
  rw [hv]
  calc
    _ = (2*u 1*(u 2-u 1)^2 - mid W (u 2) (u 1))*d^4 := by rw [←hu];ring
    _ = ((2*(u 1)^3 - W.b₄*u 1 - W.b₆)*d^2 -
          (6*(u 1)^2 + W.b₂*u 1+W.b₄)*(d^2*u 2))*d^2 := by unfold mid; ring
    _ = _ := by
      rw [h.twice,h.sq,D,preΨ'_four,ite_eq_left (by decide),mul_assoc _ d d,←pow_two,h.sq]
      unfold num den
      simp [preΨ₄]
      left
      linear_combination -(u 1)^2 * W.b_relation

theorem comparison (i : ℕ) (hi : 0 < i) (hn : i ≤ N+1) :
    V u d i = D W (u 1) d i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h₁ : i=1
    · subst i; simp [D]
    by_cases h₂ : i=2
    · subst i; simp [D]
    by_cases h₃ : i=3
    · subst i; exact h.D_three
    by_cases h₄ : i=4
    · subst i; exact h.D_four (by omega)
    rcases Nat.even_or_odd i with he|ho
    · obtain ⟨j,rfl⟩ : ∃ j, i=2*(j+3) := by
        obtain ⟨k,hk⟩ := he
        exact ⟨k-3,by omega⟩
      apply mul_right_cancel₀ h.nz
      rw [h.even (j+3) (by omega) hn,D_even,
        show j+3-1=j+2 by omega,show j+3-2=j+1 by omega,
        ih (j+2) (by omega) (by omega) (by omega),ih (j+3) (by omega) (by omega) (by omega),
        ih (j+5) (by omega) (by omega) (by omega),ih (j+1) (by omega) (by omega) (by omega),
        ih (j+4) (by omega) (by omega) (by omega)]
    · obtain ⟨j,rfl⟩ : ∃ j, i=2*(j+2)+1 := by
        obtain ⟨k,hk⟩ := ho
        exact ⟨k-2,by omega⟩
      rw [h.odd (j+2) (by omega) hn,D_odd h.sq,show j+2-1=j+1 by omega,
        ih (j+4) (by omega) (by omega) (by omega),ih (j+2) (by omega) (by omega) (by omega),
        ih (j+1) (by omega) (by omega) (by omega),ih (j+3) (by omega) (by omega) (by omega)]

end Chain
end DotsDivision
#print axioms DotsDivision.Chain.comparison

end

/- BEGIN checksummed source: DotsKummerRoots.lean -/

/-! Red20d. The multiplication law over fields, including positive
characteristic.  No invocation of a division-polynomial zero test. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F} {P : W.Point}

@[simp] theorem xc_neg (P : W.Point) : xc (-P) = xc P := by
  simp only [xc,xRep_neg]

theorem two_torsion (hp : P ≠ 0) (ht : (2:ℕ) • P = 0) :
    W.Ψ₂Sq.eval (xc P) = 0 := by
  rw [two_nsmul] at ht
  obtain ⟨t,_,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x P P
  rw [ht,sub_self,sym2x_zero_zero] at h
  cases P with
  | zero => exact (hp rfl).elim
  | some x y he =>
    rw [addSubMap_sym2x_some_self he] at h
    have hv : t * 0 = den W x := congrFun h 1
    rw [mul_zero] at hv
    change W.Ψ₂Sq.eval x = 0
    simpa [Ψ₂Sq,den] using hv.symm

theorem exact_root {n : ℕ} (hn : 2 < n) (hz : n • P = 0)
    (h : ∀ i : ℕ, 0 < i → i < n → i • P ≠ 0) :
    (W.preΨ' n).eval (xc P) = 0 := by
  obtain ⟨N,rfl⟩ : ∃ N, n = N+1 := ⟨n-1,by omega⟩
  obtain ⟨d,c⟩ := chain_of_orbit (N:=N) (P:=P) (by omega)
    (fun i hi hl => h i hi (by omega))
  have hx : orbit P N = orbit P 1 := by
    rw [succ_nsmul] at hz
    unfold orbit
    rw [eq_neg_of_add_eq_zero_left hz,xc_neg,one_smul]
  have hv := c.recoil N c.size le_rfl
  rw [hx,sub_self,zero_mul] at hv
  have hh := (mul_eq_zero.mp hv).resolve_right (c.exists_V (N-1) (by omega) (by omega))
  rw [c.comparison (N+1) (by omega) le_rfl,D,orbit,one_smul] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by split; exact c.nz; exact one_ne_zero)

theorem finite_formula {q : ℕ} (hq : 2 ≤ q) (ho : Odd q)
    (h : ∀ i : ℕ, 0 < i → i ≤ q → i • P ≠ 0) :
    (W.preΨ' q).eval (xc P) ≠ 0 ∧
      (W.Φ (q:ℤ)).eval (xc P) = xc (q • P) * ((W.preΨ' q).eval (xc P))^2 := by
  obtain ⟨n,rfl⟩ : ∃ n, q=n+1 := ⟨q-1,by omega⟩
  have hn : ¬ Even (n+1) := Nat.not_even_iff_odd.mpr ho
  have he : Even n := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j,by omega⟩
  have ht : Even (n+2) := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j+1,by omega⟩
  obtain ⟨d,c⟩ := chain_of_orbit hq h
  have hv := c.exists_V (n+1) (by omega) le_rfl
  rw [c.comparison (n+1) (by omega) (by omega),D,orbit,one_smul,ite_eq_right hn,mul_one] at hv
  refine ⟨hv,?_⟩
  have hd : W.Ψ₂Sq.eval (xc P) = d^2 := by
    rw [c.sq,orbit,one_smul];simp [Ψ₂Sq,den]
  have hh := c.recoil (n+1) hq le_rfl
  rw [show n+1-1=n by omega,c.comparison (n+1+1) (by omega) (by omega),
      c.comparison n (by omega) (by omega),c.comparison (n+1) (by omega) (by omega)] at hh
  simp only [D,ite_eq_left ht,ite_eq_left he,ite_eq_right hn,mul_one,orbit,one_smul] at hh
  rw [Nat.cast_add,Nat.cast_one,Φ_ofNat,ite_eq_left he,ite_eq_left he]
  simp only [eval_sub,eval_mul,eval_pow,eval_X,mul_one,hd]
  linear_combination -hh

end DotsDivision
#print axioms DotsDivision.exact_root
#print axioms DotsDivision.finite_formula

end

/- BEGIN checksummed source: DotsKummerZeros.lean -/

/-! Red23a. The first positive zero of the Ward net divides every
positive zero.  This treats affine orbits which hit infinity early,
including 2- and 3-torsion, without presupposing the root test. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F} {P : W.Point}

private theorem first_dvd {E : ℤ → F} (h : IsEllipticSequence E)
    (h1 : E 1 = 1) (h23 : E 2 = 0 → E 3 ≠ 0) (h34 : E 3 = 0 → E 4 ≠ 0)
    {m : ℕ} (hm : 0 < m) (hz : E m = 0)
    (hprev : ∀ i : ℕ, 0 < i → i < m → E i ≠ 0)
    (n : ℕ) (hn : E n = 0) : m ∣ n := by
  have h2 : 2 ≤ m := by
    by_contra hlt
    rw [show m = 1 by omega, Nat.cast_one, h1] at hz
    exact one_ne_zero hz
  have left : E (m-1) ≠ 0 := by
    rw [show (m:ℤ)-1=((m-1:ℕ):ℤ) by omega]
    exact hprev (m-1) (by omega) (by omega)
  have right : E (m+1) ≠ 0 := by
    by_cases ha : m = 2
    · have he : E 2 = 0 := by simpa only [ha,Nat.cast_ofNat] using hz
      rw [show (m:ℤ)+1=3 by omega]
      exact h23 he
    by_cases hb : m = 3
    · have he : E 3 = 0 := by simpa only [hb,Nat.cast_ofNat] using hz
      rw [show (m:ℤ)+1=4 by omega]
      exact h34 he
    have h3 : E 3 ≠ 0 := by
      simpa only [Nat.cast_ofNat] using hprev 3 (by decide) (by omega)
    have hu := h (m-1) 2 1
    simp only [IsEllipticNet.rel,add_zero,show (m:ℤ)-1+2=m+1 by omega,
      show (m:ℤ)-1+1=m by omega,show (2:ℤ)+1=3 by decide,show (2:ℤ)-1=1 by decide,
      h1,hz,zero_mul,mul_one,sub_zero] at hu
    intro he
    rw [he,zero_mul,zero_add] at hu
    exact mul_ne_zero (mul_ne_zero h3 left) left hu
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn₀ : n=0
    · rw [hn₀]; exact dvd_zero _
    have hn₁ : m ≤ n := by
      by_contra! hn'
      exact hprev n (by omega) hn' hn
    have hv := h ((n-m:ℕ):ℤ) m 1
    simp only [IsEllipticNet.rel,add_zero,show ((n-m:ℕ):ℤ)+(m:ℤ)=n by omega,
      hn,hz,zero_mul,mul_zero,sub_zero,zero_add] at hv
    have hk : E ((n-m:ℕ):ℤ)=0 := by
      by_contra hne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero right left) hne) hne hv
    have hs := dvd_add (ih (n-m) (by omega) hk) (dvd_refl m)
    rwa [Nat.sub_add_cancel hn₁] at hs

private theorem first_of_prime {E : ℤ → F} (h : IsEllipticSequence E)
    (h1 : E 1 = 1) (h23 : E 2 = 0 → E 3 ≠ 0) (h34 : E 3 = 0 → E 4 ≠ 0)
    {q : ℕ} (hq : q.Prime) (hz : E q = 0)
    (i : ℕ) (hi : 0 < i) (hil : i < q) : E i ≠ 0 := by
  have hh : ∃ m : ℕ, 0 < m ∧ E m = 0 := ⟨q,hq.pos,hz⟩
  obtain ⟨hm,he⟩ := Nat.find_spec hh
  have hl (j : ℕ) (hj : 0 < j) (hj' : j < Nat.find hh) : E j ≠ 0 :=
    fun h' => Nat.find_min hh hj' ⟨hj,h'⟩
  rcases (Nat.dvd_prime hq).mp (first_dvd h h1 h23 h34 hm he hl q hz) with hu|hu
  · rw [hu,Nat.cast_one,h1] at he
    exact (one_ne_zero he).elim
  · exact hl i hi (hu.symm ▸ hil)

private theorem special {x y : F} (he : W.Nonsingular x y)
    (hd : 2*y + W.a₁*x + W.a₃ = 0) : W.Ψ₃.eval x ≠ 0 := by
  obtain ⟨t,ht,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x (some x y he) (some x y he)
  have hy : y = W.negY x y := by unfold Affine.negY; linear_combination hd
  rw [add_self_of_Y_eq hy, sub_self, sym2x_zero_zero, addSubMap_sym2x_some_self he] at h
  have h0 : t * 1 = num W x := congrFun h 0
  have h1 : t * 0 = den W x := congrFun h 1
  have hx : W.Ψ₃.eval x = x * den W x - num W x := by simp [Ψ₃,den,num]; ring
  rw [hx,←h0,←h1,mul_one,mul_zero,mul_zero,zero_sub]
  exact neg_ne_zero.mpr ht

private theorem four (W : Affine F) (x : F) :
    W.preΨ₄.eval x = (6*x^2+W.b₂*x+W.b₄)*W.Ψ₃.eval x - den W x ^ 2 := by
  simp [preΨ₄,Ψ₃,den]
  linear_combination x^2 * W.b_relation

private theorem first_on_curve {x y : F} (he : W.Nonsingular x y)
    {q : ℕ} (hq : q.Prime) (hz : (W.preΨ' q).eval x = 0)
    (i : ℕ) (hi : 0 < i) (hil : i < q) :
    D W x (2*y+W.a₁*x+W.a₃) i ≠ 0 := by
  let d := 2*y+W.a₁*x+W.a₃
  have hs : d^2 = den W x := by
    dsimp [d,den,b₂,b₄,b₆]
    linear_combination 4 * ((W.equation_iff x y).mp he.1)
  let E := normEDS d (W.Ψ₃.eval x) (W.preΨ₄.eval x)
  have spec (n : ℕ) : D W x d n = E n := by
    have hv : W.Ψ₂Sq.eval x = d^2 := by rw [hs]; simp [Ψ₂Sq,den]
    have hnv : (evalRingHom x) (W.Ψ₂Sq ^ 2) = d^4 := by
      rw [map_pow,coe_evalRingHom,hv]; ring
    unfold D preΨ' E
    rw [normEDS_ofNat,← coe_evalRingHom, map_preNormEDS',hnv]
    <;> rfl
  have h23 : E 2 = 0 → E 3 ≠ 0 := by
    simp only [E,normEDS_two,normEDS_three]
    exact special he
  have h34 : E 3 = 0 → E 4 ≠ 0 := by
    intro h3
    have hd : d ≠ 0 := fun h0 => special he h0 (by simpa only [E,normEDS_three] using h3)
    simp only [E,normEDS_three] at h3
    rw [show E 4 = W.preΨ₄.eval x * d from normEDS_four ..,four,h3,
      mul_zero,zero_sub,←hs]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero 2 hd))) hd
  have hz' : E q = 0 := by rw [←spec,D,hz,zero_mul]
  change D W x d i ≠ 0
  rw [spec]
  have hEDS : IsEllipticSequence E := IsEllipticSequence.normEDS d (W.Ψ₃.eval x) (W.preΨ₄.eval x)
  exact first_of_prime hEDS (normEDS_one ..) h23 h34 hq hz' i hi hil

theorem root_killed {q : ℕ} (hq : q.Prime) (h2 : 2 < q) (hp : P ≠ 0)
    (hz : (W.preΨ' q).eval (xc P) = 0) : q • P = 0 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y he =>
    let A := some x y he
    change (W.preΨ' q).eval x = 0 at hz
    have ho := hq.odd_of_ne_two (by omega)
    have fire := first_on_curve he hq hz
    have h' : ∃ i : ℕ, 0 < i ∧ i • A = 0 := by
      by_contra hn
      exact (finite_formula (P:=A) h2.le ho (fun i hi _ h' => hn ⟨i,hi,h'⟩)).1 hz
    have le : Nat.find h' ≤ q := by
      by_contra hn
      exact (finite_formula (P:=A) h2.le ho (fun i hi hl h =>
        hn ((Nat.find_min' h' ⟨hi,h⟩).trans hl))).1 hz
    obtain ⟨hpos,ht⟩ := Nat.find_spec h'
    have eq : Nat.find h' = q := by
      by_contra hne
      have hlt := lt_of_le_of_ne le hne
      have hm (i : ℕ) (hi : 0 < i) (hil : i < Nat.find h') : i • A ≠ 0 :=
        fun hv => Nat.find_min h' hil ⟨hi,hv⟩
      have hn1 : Nat.find h' ≠ 1 := by
        intro h
        rw [h,one_smul] at ht
        exact hp ht
      by_cases hi2 : Nat.find h' = 2
      · rw [hi2,two_nsmul] at ht
        have hd : 2*y+W.a₁*x+W.a₃=0 := by
          have hy : y = W.negY x y := by
            by_contra hy
            change some x y he + some x y he = 0 at ht
            rw [add_self_of_Y_ne hy] at ht
            exact some_ne_zero _ ht
          unfold Affine.negY at hy
          linear_combination hy
        exact fire 2 (by decide) h2 (by simp [D,hd])
      · have hh := exact_root (P:=A) (by omega) ht hm
        change (W.preΨ' _).eval x = 0 at hh
        exact fire _ hpos hlt (by rw [D,hh,zero_mul])
    rw [eq] at ht
    exact ht

end DotsDivision
#print axioms DotsDivision.root_killed
end

/- BEGIN checksummed source: DotsKummerCount.lean -/

/-! Red23b. Real geometric q-torsion and the special-fibre
division polynomial.  The input "full" is purely additive. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial Finset
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F} {P : W.Point}
  {q : ℕ} [Fact q.Prime]

theorem small_ne (hp : P ≠ 0) (hz : q • P = 0)
    (i : ℕ) (hi : 0 < i) (hil : i < q) : i • P ≠ 0 := by
  intro he
  have hh : addOrderOf P ∣ i := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [addOrderOf_eq_prime hz hp] at hh
  exact hil.not_ge (Nat.le_of_dvd hi hh)

theorem root_iff (hq : 2 < q) (hp : P ≠ 0) :
    (W.preΨ' q).eval (xc P) = 0 ↔ q • P = 0 :=
  ⟨root_killed Fact.out hq hp,fun hz => exact_root hq hz (small_ne hp hz)⟩

private theorem same_x {A B : W.Point} (ha : A ≠ 0) (hb : B ≠ 0)
    (h : xc A = xc B) : A=B ∨ A= -B := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y he =>
    cases B with
    | zero => exact (hb rfl).elim
    | some x' y' he' => exact (X_eq_iff (h₁:=he) (h₂:=he')).mp h

theorem count_aux {d : ℕ} (hq : 2 < q) (hn : W.preΨ' q ≠ 0)
    (f : Fin d → W.Point) (hf : Function.Injective f) (hz : ∀ i, q • f i = 0) :
    d ≤ 2 * (W.preΨ' q).natDegree + 1 := by
  have aux (x : F) : ∃ A : W.Point, ∀ B : W.Point, B ≠ 0 → xc B = x → B=A ∨ B= -A := by
    by_cases h : ∃ A : W.Point, A ≠ 0 ∧ xc A = x
    · obtain ⟨A,ha,hx⟩ := h
      exact ⟨A,fun B hb hy => same_x hb ha (hy.trans hx.symm)⟩
    · exact ⟨0,fun B hb hy => (h ⟨B,hb,hy⟩).elim⟩
  choose g hg using aux
  let s := (W.preΨ' q).roots.toFinset
  have hb : s.card ≤ (W.preΨ' q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  let t := s.image g
  have ht : t.card ≤ (W.preΨ' q).natDegree := card_image_le.trans hb
  have hs : univ.image f ⊆ insert 0 (t ∪ t.image Neg.neg) := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    by_cases h : f i = 0
    · exact mem_insert.mpr (Or.inl h)
    have hr : xc (f i) ∈ s :=
      Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((root_iff hq h).mpr (hz i)))
    have hx : g (xc (f i)) ∈ t := mem_image_of_mem _ hr
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    rcases hg (xc (f i)) (f i) h rfl with hu | hu
    · exact Or.inl (hu.symm ▸ hx)
    · exact Or.inr (mem_image.mpr ⟨_,hx,hu.symm⟩)
  have ha := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at ha
  have hu := card_union_le t (t.image Neg.neg)
  have hv : (t.image Neg.neg).card ≤ t.card := card_image_le
  omega

variable [IsAlgClosed F] [W.IsElliptic]

theorem above (W : Affine F) [W.IsElliptic] (h2 : (2:F) ≠ 0) (x : F) :
    ∃ y, W.Nonsingular x y := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (den W x) (show 0 < 2 by decide)
  refine ⟨(d-W.a₁*x-W.a₃)/2, (Affine.equation_iff_nonsingular).mp ?_⟩
  rw [Affine.equation_iff]
  dsimp [den,b₂,b₄,b₆] at hd
  field_simp
  linear_combination hd

private theorem nonzero (hq : 2 < q) (h2 : (2:F) ≠ 0) : W.preΨ' q ≠ 0 := by
  have h4 : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h2 h2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root W.Ψ₂Sq
    (natDegree_pos_iff_degree_pos.mp (W.natDegree_Ψ₂Sq_pos h4)).ne'
  rw [Ψ₂Sq_eq] at hx
  have hΔ : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  obtain ⟨y,h,ht⟩ := (isRoot_twoTorsionPolynomial_iff ⟨h2⟩ hΔ x).mp hx
  intro hz
  have hv : q • some x y h = 0 :=
    (root_iff hq (some_ne_zero h)).mp (by rw [hz,eval_zero])
  exact small_ne (some_ne_zero h) hv 2 (by decide) hq (by rw [two_nsmul,ht])

variable [CharP F q]

/-- A nonzero q-torsion point cannot generate q² distinct killed points
in residue characteristic q. The polynomial is a nonzero constant. -/
theorem constant_of_full (hq : 2 < q)
    (full : ∀ P : W.Point, P ≠ 0 → q • P = 0 →
      ∃ f : Fin (q^2) → W.Point, Function.Injective f ∧ ∀ i, q • f i = 0) :
    ∃ c : F, c ≠ 0 ∧ W.preΨ' q = C c := by
  have h2 : (2:F) ≠ 0 := by
    intro h
    have h' : ((2:ℕ):F) = 0 := by simpa only [Nat.cast_ofNat] using h
    exact hq.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F q 2).mp h'))
  have hn : W.preΨ' q ≠ 0 := nonzero hq h2
  have ho : ¬Even q := Nat.not_even_iff_odd.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  have hd : (W.preΨ' q).natDegree < (q^2-1)/2 := by
    have hu := W.natDegree_preΨ'_le q
    rw [ite_eq_right ho] at hu
    apply lt_of_le_of_ne hu
    intro he
    apply leadingCoeff_ne_zero.mpr hn
    rw [leadingCoeff,he]
    have hc := W.coeff_preΨ' q
    rw [ite_eq_right ho,ite_eq_right ho] at hc
    exact hc.trans (CharP.cast_eq_zero F q)
  have hz : (W.preΨ' q).degree = 0 := by
    by_contra h
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ h
    obtain ⟨y,hy⟩ := above W h2 x
    obtain ⟨f,hf,hf'⟩ := full (some x y hy) (some_ne_zero hy)
      ((root_iff hq (some_ne_zero hy)).mp hx)
    have hi := count_aux hq hn f hf hf'
    omega
  have he := Polynomial.eq_C_of_degree_eq_zero hz
  refine ⟨_,?_,he⟩
  intro h
  apply hn
  rw [he,h,_root_.map_zero]

end DotsDivision
#print axioms DotsDivision.root_iff
#print axioms DotsDivision.constant_of_full
end

/- BEGIN checksummed source: DotsKummerLine.lean -/

/-! Red23c. A cyclic subgroup of order q has the right number of
distinct affine x-coordinates.  Its set of x-coordinates is stable
under any coordinate action preserving the line. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial Finset
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F} {P : W.Point}
  {q : ℕ} [Fact q.Prime]

def lineX (q : ℕ) (P : W.Point) : Finset F :=
  (range (q/2)).image fun j => xc ((j+1) • P)

private theorem equal_sign {A B : W.Point} (ha : A ≠ 0) (hb : B ≠ 0)
    (h : xc A = xc B) : A=B ∨ A= -B := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y he =>
    cases B with
    | zero => exact (hb rfl).elim
    | some x' y' he' => exact (X_eq_iff (h₁:=he) (h₂:=he')).mp h

private theorem shift_ne {a b : ℕ} (hp : P ≠ 0) (ht : q • P = 0)
    (h : a • P = b • P) (hb : b < a) (ha : a < q) : False := by
  apply small_ne hp ht (a-b) (by omega) (by omega)
  have he : (a-b) • P + b • P = 0 + b • P := by
    rw [← add_nsmul,Nat.sub_add_cancel hb.le,h,zero_add]
  exact add_right_cancel he

theorem line_card (hq : 2 < q) (hp : P ≠ 0) (ht : q • P = 0) :
    2 * (lineX q P).card + 1 = q := by
  have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := ho
  unfold lineX
  rw [card_image_of_injOn,card_range]
  · omega
  intro a ha b hb h
  have h1 : a < q/2 := mem_range.mp ha
  have h2 : b < q/2 := mem_range.mp hb
  rcases equal_sign (small_ne hp ht (a+1) (by omega) (by omega))
      (small_ne hp ht (b+1) (by omega) (by omega)) h with he|he
  · have h3 : ¬ b+1 < a+1 := fun hn => shift_ne hp ht he hn (by omega)
    have h4 : ¬ a+1 < b+1 := fun hn => shift_ne hp ht he.symm hn (by omega)
    omega
  · apply (small_ne hp ht (a+1+(b+1)) (by omega) (by omega) ?_).elim
    rw [add_nsmul,he,neg_add_cancel]

theorem line_root (hq : 2 < q) (hp : P ≠ 0) (ht : q • P = 0)
    (x : F) (hx : x ∈ lineX q P) : (W.preΨ' q).eval x = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h1 : i < q/2 := mem_range.mp hi
  apply (root_iff hq (small_ne hp ht (i+1) (by omega) (by omega))).mpr
  rw [smul_comm,ht,smul_zero]

theorem line_mem (ht : q • P = 0) (i : ℕ) (hi : i • P ≠ 0) :
    xc (i • P) ∈ lineX q P := by
  let j := i % q
  have hj : j < q := Nat.mod_lt _ (Fact.out : q.Prime).pos
  have hh : i • P = j • P := by
    conv => lhs; rw [← Nat.mod_add_div i q]
    rw [add_nsmul,Nat.mul_comm q,mul_smul,ht,smul_zero,add_zero]
  have h0 : j ≠ 0 := by
    intro h
    rw [hh,h,zero_smul] at hi
    exact hi rfl
  rw [hh]
  by_cases h : j ≤ q/2
  · exact mem_image.mpr ⟨j-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega)]⟩
  · have he : (q-j) • P = -(j • P) := by
      apply eq_neg_of_add_eq_zero_left
      rw [←add_nsmul,Nat.sub_add_cancel hj.le,ht]
    exact mem_image.mpr ⟨q-j-1,mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel (by omega),he,xc_neg]⟩

theorem line_stable (ht : q • P = 0) (g : F → F)
    (f : W.Point →+ W.Point) (hf : Function.Injective f)
    (hx : ∀ A, A ≠ 0 → g (xc A) = xc (f A))
    (hfP : ∃ n : ℕ, f P = n • P)
    (hp : P ≠ 0) (x : F) (h : x ∈ lineX q P) : g x ∈ lineX q P := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have h1 : i < q/2 := mem_range.mp hi
  have h2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hne := small_ne hp ht (i+1) (by omega) (by omega)
  obtain ⟨n,hn⟩ := hfP
  have he : f ((i+1) • P) = ((i+1)*n) • P := by rw [map_nsmul,hn,mul_smul]
  rw [hx _ hne,he]
  apply line_mem ht
  intro hz
  exact hne (hf (he.trans (hz.trans (_root_.map_zero f).symm)))

end DotsDivision
#print axioms DotsDivision.line_card
#print axioms DotsDivision.line_root
#print axioms DotsDivision.line_stable
end

/- BEGIN checksummed source: DotsCMNoRoot.lean -/

/-! A CM endomorphism with irreducible residue polynomial forces two
independent q-torsion directions as soon as there is one. We do not
assume a vector space structure, a basis or a nonzero point.
The result will be used both on the characteristic-zero source and
on its reduction. No assertion about the existence of a CM model is made.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCM
variable {A : Type*} [AddCommGroup A] {q : ℕ} {P : A} {u v : ℤ}

def axis (h : q • P=0) : ZMod q →+ A :=
  ZMod.lift q ⟨{ toFun := fun a : ℤ => a • P
                 map_zero' := zero_smul ℤ _
                 map_add' := fun a b => add_smul a b P }, by
    change (q:ℤ) • P=0
    simpa only [natCast_zsmul] using h⟩

theorem axis_cast (h : q • P=0) (a : ℤ) : axis h (a : ZMod q)=a • P :=
  ZMod.lift_coe _ _ _

theorem axis_left (h : q • P=0) : axis h 1=P := by
  simpa only [Int.cast_one, one_smul] using axis_cast h 1

def pair (T : A →+ A) (h : q • P=0) : ZMod q × ZMod q →+ A where
  toFun z := axis h z.1 + T (axis h z.2)
  map_zero' := by
    change axis h 0 + T (axis h 0)=0
    rw [map_zero,map_zero,add_zero]
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change axis h (a+c)+T (axis h (b+d))=axis h a+T (axis h b)+(axis h c+T (axis h d))
    rw [map_add,map_add,map_add,add_add_add_comm]

theorem pair_cast (T : A →+ A) (h : q • P=0) (a b : ℤ) :
    pair T h (a,b)=a • P+b • T P := by
  change axis h (a:ZMod q)+T (axis h (b:ZMod q))=_
  rw [axis_cast,axis_cast,map_zsmul]

theorem pair_torsion (T : A →+ A) (h : q • P=0) (z : ZMod q × ZMod q) :
    q • pair T h z=0 := by
  rcases z with ⟨a,b⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  rw [pair_cast,smul_add,smul_comm q a,smul_comm q b,←map_nsmul,h,
      map_zero,smul_zero,smul_zero,add_zero]

/-- The quadratic norm annihilates an integral relation. -/
theorem relation (T : A →+ A) (ht : T (T P)=u • P+v • T P)
    {a b : ℤ} (h : a • P+b • T P=0) :
    ((a+b*v)*a-b*(b*u)) • P=0 := by
  have h' := congrArg T h
  rw [map_add,map_zsmul,map_zsmul,map_zero,ht,smul_add,smul_smul,smul_smul,
      add_left_comm,←add_smul] at h'
  rw [sub_smul,sub_eq_zero,mul_smul,mul_smul,eq_neg_of_add_eq_zero_left h,
    eq_neg_of_add_eq_zero_left h',smul_neg,smul_neg,smul_comm]

variable [Fact q.Prime]

def IrreducibleAt (u v : ℤ) (q : ℕ) := ∀ r : ZMod q, r^2≠u+v*r

theorem anisotropic (hn : IrreducibleAt u v q) {a b : ZMod q}
    (he : (a+b*v)*a-b*(b*u)=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · simp only [hb,zero_mul,add_zero,sub_zero] at he
    exact ⟨(mul_eq_zero.mp he).elim id id,hb⟩
  let r := -a/b
  have ha : a= -(r*b) := (neg_neg a).symm.trans (congrArg Neg.neg (div_mul_cancel₀ (-a) hb).symm)
  exfalso
  apply hn r
  apply sub_eq_zero.mp
  have hz : b*b*(r^2-((u:ZMod q)+v*r))=0 := by
    rw [←he,ha]
    ring
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hb hb)

theorem independent (T : A →+ A) (ht : T (T P)=u • P+v • T P)
    (hn : IrreducibleAt u v q) (hp : P≠0) (h : q • P=0) :
    Function.Injective (pair T h) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ hz
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  rw [pair_cast] at hz
  have ho : addOrderOf P=q := addOrderOf_eq_prime h hp
  have hd : (q:ℤ) ∣ (a+b*v)*a-b*(b*u) := by
    rw [←ho]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr (relation T ht hz)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_add] at he
  exact Prod.ext (anisotropic hn he).1 (anisotropic hn he).2

/-- Characteristic-q application: a single nontrivial geometric point
would already force q² distinct points on the special fibre. -/
theorem full (T : A →+ A) (ht : ∀ P : A, q • P=0 → T (T P)=u • P+v • T P)
    (hn : IrreducibleAt u v q) (P : A) (hp : P≠0) (h : q • P=0) :
    ∃ f : Fin (q^2) → A, Function.Injective f ∧ ∀ i, q • f i=0 := by
  let e : Fin (q^2) ≃ ZMod q × ZMod q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,pow_two])
  exact ⟨pair T h ∘ e,(independent T (ht P h) hn hp h).comp e.injective,
    fun i => pair_torsion T h (e i)⟩

theorem old_order {p b N c n : ℕ} (he : b^2+p=4*N*c)
    (hi : ¬IsSquare (-(p:ZMod q))) (hc : ¬q∣n) :
    IrreducibleAt (-((n:ℤ)^2*N*c)) (-((n:ℤ)*b)) q := by
  have hh : (b:ZMod q)^2+p=4*N*c := by
    simpa using congrArg (Nat.castRingHom (ZMod q)) he
  have nn : (n:ZMod q)≠0 := fun h => hc ((CharP.cast_eq_zero_iff _ q n).mp h)
  intro r hr
  simp only [Int.cast_neg,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at hr
  apply hi
  refine ⟨(2*r+n*b)/n,?_⟩
  rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 nn)]
  calc
    _ = ((b:ZMod q)^2-4*N*c)*n^2 := by
      rw [←hh]
      ring
    _ = (2*r+n*b)^2 := by
      have hh' : r^2 = -((n:ZMod q)^2*N*c)+ -(n*b:ZMod q)*r := hr
      calc
        _ = 4*(-((n:ZMod q)^2*N*c)+ -(n*b:ZMod q)*r)+4*r*n*b+(n*b:ZMod q)^2 := by ring
        _ = _ := by rw [←hh'];ring

end DotsCM
#print axioms DotsCM.independent
#print axioms DotsCM.full
#print axioms DotsCM.old_order

end

/- BEGIN checksummed source: DotsKummerCM.lean -/

/-! Red23d. Uniform characteristic-zero and inert-place consequences
for an actual affine Weierstrass model.  The residue action below is a
quadratic action on the whole geometric group, not an assumption about
the size, nonvanishing or ramification of its q-torsion. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial
open scoped Classical

variable {F : Type*} [Field F] {W : Affine F} {q : ℕ} [Fact q.Prime]

section Generic
variable [CharZero F]

theorem bound (hq : 2 < q) {d : ℕ} (f : Fin d → W.Point)
    (hf : Function.Injective f) (hz : ∀ i, q • f i = 0) : d ≤ q^2 := by
  have hn : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have ha := count_aux hq (W.preΨ'_ne_zero hn) f hf hz
  have ho : ¬ Even q :=
    Nat.not_even_iff_odd.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  rw [W.natDegree_preΨ' hn,ite_eq_right ho] at ha
  have hu : 0 < q^2 := pow_pos (Fact.out : q.Prime).pos _
  omega

theorem exhausted (hq : 2 < q) (f : Fin (q^2) → W.Point)
    (hf : Function.Injective f) (hz : ∀ i, q • f i = 0)
    {P : W.Point} (hp : q • P = 0) : ∃ i, f i = P := by
  by_contra h
  have hn : P ∉ Set.range f := h
  have hi := Fin.cons_injective_of_injective hn hf
  have hb := bound hq _ hi (by
    intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => exact hz j)
  exact Nat.not_succ_le_self _ hb

theorem exists_killed [IsAlgClosed F] (W : Affine F) [W.IsElliptic]
    (hq : 2 < q) : ∃ P : W.Point, P ≠ 0 ∧ q • P = 0 := by
  have hn : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (W.preΨ' q)
    (natDegree_pos_iff_degree_pos.mp (W.natDegree_preΨ'_pos hq hn)).ne'
  obtain ⟨y,hy⟩ := above W (by norm_num) x
  exact ⟨some x y hy,some_ne_zero hy,(root_iff hq (some_ne_zero hy)).mp hx⟩

end Generic

section Special
variable [IsAlgClosed F] [W.IsElliptic] [CharP F q]

theorem constant_CM (hq : 2 < q) {u v : ℤ}
    (T : W.Point →+ W.Point) (ht : ∀ P, T (T P) = u • P + v • T P)
    (hn : DotsCM.IrreducibleAt u v q) :
    ∃ c : F, c ≠ 0 ∧ W.preΨ' q = C c :=
  constant_of_full hq (DotsCM.full T (fun P _ => ht P) hn)

theorem constant_old_order (hq : 2 < q) {p b N d n : ℕ}
    (he : b^2+p=4*N*d) (hi : ¬IsSquare (-(p:ZMod q))) (hc : ¬q ∣ n)
    (T : W.Point →+ W.Point)
    (ht : ∀ P, T (T P) = -((n:ℤ)^2*N*d) • P + -((n:ℤ)*b) • T P) :
    ∃ c : F, c ≠ 0 ∧ W.preΨ' q = C c :=
  constant_CM hq T ht (DotsCM.old_order he hi hc)

end Special
end DotsDivision
#print axioms DotsDivision.bound
#print axioms DotsDivision.exhausted
#print axioms DotsDivision.exists_killed
#print axioms DotsDivision.constant_old_order

end

/- BEGIN checksummed source: DotsKummerDouble.lean -/

/-! Red24a. The actual homogeneous duplication pair is base-point free
over every reduced ring on which the Weierstrass discriminant is a unit.
In particular this holds over k[X], even when k is finite. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

def d₀ (W : WeierstrassCurve R) (x y : R) : R :=
  x^4 - W.b₄*x^2*y^2 - 2*W.b₆*x*y^3 - W.b₈*y^4

def d₁ (W : WeierstrassCurve R) (x y : R) : R :=
  4*x^3*y + W.b₂*x^2*y^2 + 2*W.b₄*x*y^3 + W.b₆*y^4

theorem d₀_map (f : R →+* S) (W : WeierstrassCurve R) (x y : R) :
    f (d₀ W x y) = d₀ (W.map f) (f x) (f y) := by
  simp only [d₀,map_sub,map_mul,map_pow,map_ofNat,map_b₄,map_b₆,map_b₈]

theorem d₁_map (f : R →+* S) (W : WeierstrassCurve R) (x y : R) :
    f (d₁ W x y) = d₁ (W.map f) (f x) (f y) := by
  simp only [d₁,map_add,map_mul,map_pow,map_ofNat,map_b₂,map_b₄,map_b₆]

theorem d₀_scale (W : WeierstrassCurve R) (z x y : R) :
    d₀ W (z*x) (z*y) = z^4*d₀ W x y := by unfold d₀; ring

theorem d₁_scale (W : WeierstrassCurve R) (z x y : R) :
    d₁ W (z*x) (z*y) = z^4*d₁ W x y := by unfold d₁; ring

theorem no_base [IsReduced R] (W : WeierstrassCurve R) [W.IsElliptic]
    {x y : R} (h : x ≠ 0 ∨ y ≠ 0) : d₀ W x y ≠ 0 ∨ d₁ W x y ≠ 0 := by
  let p := ![x^2,2*x*y,y^2]
  have hp : p ≠ 0 := by
    intro hh
    rcases h with hx|hy
    · exact hx (eq_zero_of_pow_eq_zero (n:=2) (congrFun hh 0))
    · exact hy (eq_zero_of_pow_eq_zero (n:=2) (congrFun hh 2))
  have he : (fun i => MvPolynomial.eval p (W.addSubMap i)) =
      ![d₀ W x y,d₁ W x y,0] := by
    ext i : 1
    fin_cases i <;> simp [p,addSubMap,d₀,d₁] <;> ring
  by_contra! hz
  apply W.addSubMap_ne_zero hp
  rw [he,hz.1,hz.2]
  ext i : 1
  fin_cases i <;> rfl

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.no_base

end

/- BEGIN checksummed source: DotsKummerGauss.lean -/

/-! Red24b. A pole-preserving projective rational map in the local
coordinate Y/X, commuting with duplication in the original field.
An integral pair is only assumed primitive, not good after reduction.
The comparison constant is solved in the original field first. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial Finset WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

def post₀ (W : WeierstrassCurve R) (A B : R[X]) : R[X] :=
  d₀ (W.map C) A B

def post₁ (W : WeierstrassCurve R) (A B : R[X]) : R[X] :=
  d₁ (W.map C) A B

theorem post₀_map (f : R →+* S) (W : WeierstrassCurve R) (A B : R[X]) :
    (post₀ W A B).map f = post₀ (W.map f) (A.map f) (B.map f) := by
  simp only [post₀,d₀,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,map_b₄,map_b₆,map_b₈,Polynomial.map_C]

theorem post₁_map (f : R →+* S) (W : WeierstrassCurve R) (A B : R[X]) :
    (post₁ W A B).map f = post₁ (W.map f) (A.map f) (B.map f) := by
  simp only [post₁,d₁,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,map_b₂,map_b₄,map_b₆,Polynomial.map_C]

def pull (W : WeierstrassCurve R) (n : ℕ) (A : R[X]) : R[X] :=
  ∑ i ∈ range (n+1), C (A.coeff i) *
    (post₀ W 1 X)^(n-i) * (post₁ W 1 X)^i

theorem pull_map (f : R →+* S) (W : WeierstrassCurve R) (n : ℕ) (A : R[X]) :
    (pull W n A).map f = pull (W.map f) n (A.map f) := by
  unfold pull
  rw [←coe_mapRingHom,_root_.map_sum]
  simp only [coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    post₀_map,post₁_map,Polynomial.map_one,map_X,coeff_map]

theorem pull_zero (W : WeierstrassCurve R) (n : ℕ) (A : R[X]) :
    (pull W n A).eval 0 = A.eval 0 := by
  unfold pull
  rw [eval_finsetSum, sum_eq_single_of_mem 0 (mem_range.mpr n.succ_pos)]
  · simp [post₀,d₀,coeff_zero_eq_eval_zero]
  · intro i _ hi
    have he : (post₁ W 1 X).eval 0 = 0 := by simp [post₁,d₁]
    rw [eval_mul,eval_pow,he,zero_pow hi,mul_zero]

/-- Composition before and after the fixed lift D, using the same
degree and scalar in both coordinates. No residue variables occur. -/
def Exchange (W : WeierstrassCurve R) (n : ℕ) (A B : R[X]) (c : R) : Prop :=
  post₀ W A B = C c * pull W n A ∧ post₁ W A B = C c * pull W n B

theorem Exchange.scale {W : WeierstrassCurve R} {n : ℕ} {A B : R[X]} {c : R}
    (h : Exchange W n A B c) (z : R) :
    Exchange W n (C z * A) (C z * B) (z^3*c) := by
  have hp (P : R[X]) : pull W n (C z * P) = C z * pull W n P := by
    unfold pull
    rw [Finset.mul_sum]
    simp only [coeff_C_mul,_root_.map_mul,mul_assoc]
  constructor
  · rw [show post₀ W (C z * A) (C z * B) = C z ^ 4 * post₀ W A B from d₀_scale ..,
      h.1,hp,_root_.map_mul,_root_.map_pow]
    ring
  · rw [show post₁ W (C z * A) (C z * B) = C z ^ 4 * post₁ W A B from d₁_scale ..,
      h.2,hp,_root_.map_mul,_root_.map_pow]
    ring

theorem Exchange.scalar {F : Type*} [Field F] {W : WeierstrassCurve F}
    {n : ℕ} {A B : F[X]} {c : F} (h : Exchange W n A B c)
    (ha : A.eval 0 ≠ 0) (hb : B.eval 0 = 0) : c = (A.eval 0)^3 := by
  have he := congrArg (eval (0:F)) h.1
  rw [eval_mul,eval_C,pull_zero] at he
  have hz : (post₀ W A B).eval 0 = (A.eval 0)^4 := by simp [post₀,d₀,hb]
  rw [hz,show (A.eval 0)^4 = (A.eval 0)^3 * A.eval 0 from pow_succ _ 3] at he
  exact (mul_right_cancel₀ ha he).symm

variable {F k : Type*} [Field F] [Field k]

theorem gauss {W : WeierstrassCurve R} {n : ℕ} {A B : R[X]} {c : F}
    (t : R →+* F) (ht : Function.Injective t) (r : R →+* k)
    [(W.map r).IsElliptic]
    (hp : A.map r ≠ 0 ∨ B.map r ≠ 0)
    (ha : t (A.eval 0) ≠ 0) (hb : t (B.eval 0) = 0)
    (he : Exchange (W.map t) n (A.map t) (B.map t) c) :
    c = t ((A.eval 0)^3) ∧ r (A.eval 0) ≠ 0 ∧
      r ((A.eval 0)^3) ≠ 0 ∧ (pull W n A).map r ≠ 0 ∧
      (post₀ W A B).map r ≠ 0 := by
  have hc : c = t ((A.eval 0)^3) := by
    rw [_root_.map_pow]
    simpa only [eval_zero_map] using he.scalar (by rwa [eval_zero_map]) (by rwa [eval_zero_map])
  have hu : Exchange W n A B ((A.eval 0)^3) := by
    constructor
    · apply Polynomial.map_injective t ht
      rw [post₀_map,Polynomial.map_mul,Polynomial.map_C,pull_map,←hc]
      exact he.1
    · apply Polynomial.map_injective t ht
      rw [post₁_map,Polynomial.map_mul,Polynomial.map_C,pull_map,←hc]
      exact he.2
  have hn : r ((A.eval 0)^3) ≠ 0 := by
    intro hz
    have h₀ := congrArg (Polynomial.map r) hu.1
    have h₁ := congrArg (Polynomial.map r) hu.2
    rw [post₀_map,Polynomial.map_mul,Polynomial.map_C,hz,_root_.map_zero,zero_mul] at h₀
    rw [post₁_map,Polynomial.map_mul,Polynomial.map_C,hz,_root_.map_zero,zero_mul] at h₁
    exact (no_base ((W.map r).map C) hp).elim (fun H => H h₀) (fun H => H h₁)
  have hu₀ : r (A.eval 0) ≠ 0 := by
    intro hz
    exact hn (by rw [_root_.map_pow,hz,zero_pow (by decide : (3:ℕ) ≠ 0)])
  have hl : (pull W n A).map r ≠ 0 := by
    intro hz
    apply hu₀
    rw [←pull_zero W n A,←eval_zero_map,hz,eval_zero]
  refine ⟨hc,hu₀,hn,hl,?_⟩
  rw [hu.1,Polynomial.map_mul,Polynomial.map_C]
  exact mul_ne_zero (C_ne_zero.mpr hn) hl

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.gauss

end

/- BEGIN checksummed source: DotsKummerNormalize.lean -/

/-! Red24c. A single primitive integral representative, scaled after the
original map was given. No assumption that any prescribed lift has
unit leading term or good reduction. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial Finset
open scoped Classical

variable {R F k : Type*} [CommRing R] [Field F] [Field k]

private theorem rescale (t : R →+* F)
    (hv : ∀ x : F, x ∈ Set.range t ∨ x⁻¹ ∈ Set.range t)
    {s : Finset F} {p : F} (hp : p ∈ s) (hp' : p ≠ 0)
    (v : Finset F) (hvs : v ⊆ s) :
    ∃ u : F, u ≠ 0 ∧ (∃ a ∈ s, u*a = 1) ∧ ∀ a ∈ v, u*a ∈ Set.range t := by
  induction v using Finset.induction_on with
  | empty => exact ⟨_,inv_ne_zero hp',⟨p,hp,inv_mul_cancel₀ hp'⟩,by simp⟩
  | @insert i v _ ih =>
    obtain ⟨u,hu,hi,hs⟩ := ih (fun _ hm => hvs (mem_insert_of_mem hm))
    by_cases hm : u*i ∈ Set.range t
    · exact ⟨u,hu,hi,(forall_mem_insert _ _ _).mpr ⟨hm,hs⟩⟩
    have hn : u*i ≠ 0 := fun h => hm ⟨0,(_root_.map_zero t).trans h.symm⟩
    obtain ⟨r,hr⟩ := (hv _).resolve_left hm
    have he : (u*i)⁻¹*u*i = 1 := by rw [mul_assoc,inv_mul_cancel₀ hn]
    refine ⟨_,mul_ne_zero (inv_ne_zero hn) hu,⟨i,hvs (mem_insert_self ..),he⟩,?_⟩
    intro a ha
    rcases mem_insert.mp ha with ha | ha
    · subst a
      exact ⟨1,(_root_.map_one t).trans he.symm⟩
    · obtain ⟨b,hb⟩ := hs a ha
      exact ⟨r*b,by rw [_root_.map_mul,hr,hb,mul_assoc]⟩

private theorem lift_poly (t : R →+* F) (A : F[X]) (u : F)
    (h : ∀ i ∈ A.support, u*A.coeff i ∈ Set.range t) :
    ∃ P : R[X], P.map t = C u * A := by
  choose c hc using (show ∀ i, ∃ c : R, t c = u * A.coeff i from by
    intro i
    by_cases hi : i ∈ A.support
    · exact h i hi
    exact ⟨0,by rw [notMem_support_iff.mp hi,mul_zero,_root_.map_zero]⟩)
  refine ⟨∑ i ∈ A.support, C (c i) * X^i,?_⟩
  rw [←coe_mapRingHom,_root_.map_sum]
  conv => rhs; rw [A.as_sum_support_C_mul_X_pow,Finset.mul_sum]
  simp only [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_C,
    map_X,hc,_root_.map_mul,mul_assoc]

theorem primitive (t : R →+* F) (ht : Function.Injective t) (r : R →+* k)
    (hv : ∀ x : F, x ∈ Set.range t ∨ x⁻¹ ∈ Set.range t)
    (A B : F[X]) (ha : A.eval 0 ≠ 0) :
    ∃ (u : F) (P Q : R[X]), u ≠ 0 ∧ P.map t = C u * A ∧ Q.map t = C u * B ∧
      (P.map r ≠ 0 ∨ Q.map r ≠ 0) := by
  let s := A.support.image A.coeff ∪ B.support.image B.coeff
  have hp : A.coeff 0 ∈ s := mem_union.mpr (Or.inl
    (mem_image_of_mem _ (Polynomial.mem_support_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))))
  obtain ⟨u,hu,⟨a,ha',hd⟩,hs⟩ := rescale t hv hp (by rwa [coeff_zero_eq_eval_zero]) s
    (Finset.Subset.refl s)
  obtain ⟨P,hP⟩ := lift_poly t A u (fun i hi =>
    hs _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hi))))
  obtain ⟨Q,hQ⟩ := lift_poly t B u (fun i hi =>
    hs _ (mem_union.mpr (Or.inr (mem_image_of_mem _ hi))))
  have aux {p : R[X]} {b : F[X]} (h : p.map t = C u * b)
      (hb : a ∈ b.support.image b.coeff) : p.map r ≠ 0 := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hb
    have h1 : p.coeff i = 1 := ht (by
      rw [←coeff_map,h,coeff_C_mul,hi,hd,_root_.map_one])
    intro h0
    have h2 : r (p.coeff i) = 0 := by rw [←coeff_map,h0,coeff_zero]
    rw [h1,_root_.map_one] at h2
    exact one_ne_zero h2
  exact ⟨u,P,Q,hu,hP,hQ,(mem_union.mp ha').imp (aux hP) (aux hQ)⟩

/-- The map is given only over F. At the same place, a primitive
representative exists and its image of infinity remains infinity. -/
theorem at_infinity {W : WeierstrassCurve R} {n : ℕ} {A B : F[X]} {c : F}
    (t : R →+* F) (ht : Function.Injective t) (r : R →+* k)
    (hv : ∀ x : F, x ∈ Set.range t ∨ x⁻¹ ∈ Set.range t)
    [(W.map r).IsElliptic] (ha : A.eval 0 ≠ 0) (hb : B.eval 0 = 0)
    (he : Exchange (W.map t) n A B c) :
    ∃ (u : F) (P Q : R[X]), u ≠ 0 ∧ P.map t = C u * A ∧ Q.map t = C u * B ∧
      r (P.eval 0) ≠ 0 ∧ Q.eval 0 = 0 := by
  obtain ⟨u,P,Q,hu,hP,hQ,hpr⟩ := primitive t ht r hv A B ha
  have h1 : t (P.eval 0) ≠ 0 := by
    rw [←eval_zero_map,hP,eval_mul,eval_C]
    exact mul_ne_zero hu ha
  have h2 : t (Q.eval 0) = 0 := by rw [←eval_zero_map,hQ,eval_mul,hb,mul_zero]
  have h3 : Exchange (W.map t) n (P.map t) (Q.map t) (u^3*c) := by
    rw [hP,hQ]; exact he.scale u
  exact ⟨u,P,Q,hu,hP,hQ,(gauss t ht r hpr h1 h2 h3).2.1,ht (h2.trans (_root_.map_zero t).symm)⟩

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.at_infinity

end

/- BEGIN checksummed source: DotsKummerDisplay.lean -/

/-! Red24d. Projective rational formula for a genuine homomorphism on
the characteristic-zero geometric group. We derive, rather than assume,
the common scalar comparing the two compositions. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial Finset WeierstrassCurve WeierstrassCurve.Affine.Point
open scoped Classical
variable {F : Type*} [Field F] {W : Affine F}

def yc (P : W.Point) : F := P.xRep 1

def Rep (P : W.Point) (x y : F) : Prop :=
  ∃ u : F, u ≠ 0 ∧ x = u*xc P ∧ y = u*yc P

def form (n : ℕ) (A : F[X]) (x y : F) : F :=
  ∑ i ∈ range (n+1), A.coeff i * x^(n-i) * y^i

structure Displays (T : W.Point →+ W.Point) (n : ℕ) (A B : F[X]) : Prop where
  top : A.natDegree ≤ n
  bot : B.natDegree ≤ n
  formula : ∀ P, Rep (T P) (form n A (xc P) (yc P)) (form n B (xc P) (yc P))

variable {n : ℕ} {A B : F[X]} {P : W.Point} {T : W.Point →+ W.Point} {x y : F}

theorem Rep.nonzero (h : Rep P x y) : x ≠ 0 ∨ y ≠ 0 := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  cases P with
  | zero => exact Or.inl (mul_ne_zero hu (show (1:F) ≠ 0 from one_ne_zero))
  | some => exact Or.inr (by simpa [yc] using hu)

theorem Rep.scale (h : Rep P x y) {z : F} (hz : z ≠ 0) : Rep P (z*x) (z*y) := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  exact ⟨z*u,mul_ne_zero hz hu,(mul_assoc ..).symm,(mul_assoc ..).symm⟩

theorem Rep.double (h : Rep P x y) :
    Rep (P+P) (d₀ W x y) (d₁ W x y) := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  rw [d₀_scale,d₁_scale]
  apply Rep.scale _ (pow_ne_zero 4 hu)
  cases P with
  | zero =>
    change Rep ((0 : W.Point) + 0) (d₀ W 1 0) (d₁ W 1 0)
    rw [add_zero]
    refine ⟨1,one_ne_zero,?_,?_⟩ <;> simp [d₀,d₁,xc,yc]
  | some x y he =>
    let Q := some x y he
    obtain ⟨v,hv,H⟩ := sym2x_add_sub_eq_addSubMap_sym2x Q Q
    have ht (S : W.Point) : sym2x S 0 = ![xc S,yc S,0] := by
      cases S with
      | zero => exact sym2x_zero_zero
      | some _ _ hs => exact sym2x_some_zero hs
    rw [sub_self,ht] at H
    unfold Q at H
    rw [addSubMap_sym2x_some_self he] at H
    have h₀ : v * xc (Q+Q) = num W x := congrFun H 0
    have h₁ : v * yc (Q+Q) = den W x := congrFun H 1
    refine ⟨v,hv,?_,?_⟩
    · simpa [xc,yc,num,d₀,Q] using h₀.symm
    · simpa [xc,yc,den,d₁,Q] using h₁.symm

theorem form_scale (n : ℕ) (A : F[X]) (u x y : F) :
    form n A (u*x) (u*y) = u^n * form n A x y := by
  unfold form
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow,mul_pow]
  have he : u^(n-i)*u^i = u^n := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  linear_combination A.coeff i * x^(n-i) * y^i * he

theorem form_one (ha : A.natDegree ≤ n) (z : F) : form n A 1 z = A.eval z := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ha)]
  simp only [form,one_pow,mul_one]

theorem Displays.image (h : Displays T n A B) (hx : Rep P x y) :
    Rep (T P) (form n A x y) (form n B x y) := by
  obtain ⟨u,hu,rfl,rfl⟩ := hx
  rw [form_scale,form_scale]
  exact (h.formula P).scale (pow_ne_zero n hu)

theorem Displays.at_zero (h : Displays T n A B) : A.eval 0 ≠ 0 ∧ B.eval 0 = 0 := by
  have hh := h.formula 0
  change Rep (T 0) (form n A 1 0) (form n B 1 0) at hh
  rw [_root_.map_zero, form_one h.top, form_one h.bot] at hh
  obtain ⟨u,hu,h₀,h₁⟩ := hh
  rw [h₀,h₁]
  simpa [xc,yc] using hu

theorem eval_post₀ (W : WeierstrassCurve F) (A B : F[X]) (z : F) :
    (post₀ W A B).eval z = d₀ W (A.eval z) (B.eval z) := by
  simp [post₀,d₀]

theorem eval_post₁ (W : WeierstrassCurve F) (A B : F[X]) (z : F) :
    (post₁ W A B).eval z = d₁ W (A.eval z) (B.eval z) := by
  simp [post₁,d₁]

theorem eval_pull (W : WeierstrassCurve F) (n : ℕ) (A : F[X]) (z : F) :
    (pull W n A).eval z = form n A (d₀ W 1 z) (d₁ W 1 z) := by
  simp only [pull,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_post₀,
    eval_post₁,eval_one,eval_X,form]

variable [CharZero F] [IsAlgClosed F] [W.IsElliptic]

theorem Displays.common (h : Displays T n A B) (z : F) :
    ∃ Q : W.Point, Rep Q ((post₀ W A B).eval z) ((post₁ W A B).eval z) ∧
      Rep Q ((pull W n A).eval z) ((pull W n B).eval z) := by
  have hh : ∃ P : W.Point, Rep P 1 z := by
    by_cases hz : z = 0
    · exact ⟨0,1,one_ne_zero,(one_mul _).symm,by simp [hz,yc]⟩
    obtain ⟨y,hy⟩ := above W (by norm_num) z⁻¹
    refine ⟨some z⁻¹ y hy,z,hz,(mul_inv_cancel₀ hz).symm,(mul_one _).symm⟩
  obtain ⟨P,hp⟩ := hh
  have hr := h.image hp
  rw [form_one h.top,form_one h.bot] at hr
  refine ⟨T (P+P),?_,?_⟩
  · rw [_root_.map_add,eval_post₀,eval_post₁]
    exact hr.double
  · rw [eval_pull,eval_pull]
    exact h.image hp.double

theorem Displays.exchange (h : Displays T n A B) : ∃ c, Exchange W n A B c := by
  let L := pull W n A
  let M := pull W n B
  let U := post₀ W A B
  let V := post₁ W A B
  have he : U*M=V*L := by
    apply Polynomial.funext
    intro z
    obtain ⟨Q,⟨a,_,ha,hb⟩,⟨b,_,hc,hd⟩⟩ := h.common z
    dsimp [U,V,L,M]
    rw [eval_mul,eval_mul,ha,hb,hc,hd]
    ring
  have hp : IsCoprime L M := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F L M).mpr
    intro z
    obtain ⟨_,_,hz⟩ := h.common z
    simpa only [coe_aeval_eq_eval] using hz.nonzero
  obtain ⟨u,v,hu⟩ := hp
  let D := u*U+v*V
  have h₀ : U = D*L := by dsimp [D]; linear_combination -U * hu + v * he
  have h₁ : V = D*M := by dsimp [D]; linear_combination -V * hu - u * he
  have hd : D.degree = 0 := by
    by_contra ht
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root D ht
    obtain ⟨Q,hQ,_⟩ := h.common z
    have hs : U.eval z ≠ 0 ∨ V.eval z ≠ 0 := hQ.nonzero
    rw [h₀,h₁,eval_mul,eval_mul,show D.eval z=0 from hz,zero_mul,zero_mul] at hs
    exact hs.elim (fun hu' => hu' rfl) (fun hv' => hv' rfl)
  have hh := eq_C_of_degree_eq_zero hd
  exact ⟨_,h₀.trans (congrArg (· * L) hh),h₁.trans (congrArg (· * M) hh)⟩

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.Displays.exchange

end

/- BEGIN checksummed source: DotsKummerOut.lean -/

/-! Red24e. At the actual valuation ring, a characteristic-zero group
homomorphism given by projective polynomials preserves points reducing
to infinity. No action on the residue fibre is postulated. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial WeierstrassCurve
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {W : WeierstrassCurve R} {E : Affine F}

structure Place (t : R →+* F) (r : R →+* k) : Prop where
  inj : Function.Injective t
  total : ∀ x : F, x ∈ Set.range t ∨ x⁻¹ ∈ Set.range t
  units : ∀ a : R, r a ≠ 0 → (t a)⁻¹ ∈ Set.range t

def Out (t : R →+* F) (P : E.Point) : Prop :=
  P = 0 ∨ xc P ∉ Set.range t

variable {t : R →+* F} {r : R →+* k}

theorem Place.small (v : Place t r) {x : F} (h : x ∉ Set.range t) :
    x ≠ 0 ∧ ∃ a, t a = x⁻¹ ∧ r a = 0 := by
  obtain ⟨a,ha⟩ := (v.total x).resolve_left h
  have hx : x ≠ 0 := fun hh => h ⟨0,(_root_.map_zero t).trans hh.symm⟩
  refine ⟨hx,a,ha,?_⟩
  by_contra he
  exact h (by simpa only [ha,inv_inv] using v.units a he)

theorem Place.outside (v : Place t r) {x : F} (hx : x ≠ 0)
    {a : R} (ha : t a = x⁻¹) (hr : r a = 0) : x ∉ Set.range t := by
  rintro ⟨b,hb⟩
  have hh : a*b=1 := v.inj (by rw [_root_.map_mul,ha,hb,inv_mul_cancel₀ hx,_root_.map_one])
  apply (show (0:k) ≠ 1 from zero_ne_one)
  simpa only [_root_.map_mul,hr,zero_mul,_root_.map_one] using congrArg r hh

theorem yc_one {P : E.Point} (hp : P ≠ 0) : yc P = 1 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

theorem Displays.affine {T : E.Point →+ E.Point} {n : ℕ} {A B : F[X]}
    (h : Displays T n A B) {P : E.Point} (hp : P ≠ 0)
    (hx : xc P ≠ 0) (hq : T P ≠ 0) :
    A.eval (xc P)⁻¹ = xc (T P) * B.eval (xc P)⁻¹ := by
  have hh : Rep P 1 (xc P)⁻¹ :=
    ⟨_,inv_ne_zero hx,(inv_mul_cancel₀ hx).symm,by rw [yc_one hp,mul_one]⟩
  have he := h.image hh
  rw [form_one h.top,form_one h.bot] at he
  obtain ⟨u,_,hu,hv⟩ := he
  rw [hu,hv,yc_one hq,mul_one,mul_comm]

theorem eval_lift (f : R →+* F) (P : R[X]) (u : R) :
    f (P.eval u) = (P.map f).eval (f u) := by
  rw [eval_map,eval₂_at_apply]

theorem Displays.preserves [CharZero F] [IsAlgClosed F]
    [(W.map t).IsElliptic] [(W.map r).IsElliptic] (v : Place t r)
    {T : (W.map t).toAffine.Point →+ (W.map t).toAffine.Point}
    {n : ℕ} {A B : F[X]} (h : Displays T n A B)
    {P : (W.map t).toAffine.Point} (hp : Out t P) : Out t (T P) := by
  by_cases hp₀ : P = 0
  · exact Or.inl (by rw [hp₀,_root_.map_zero])
  by_cases hq₀ : T P = 0
  · exact Or.inl hq₀
  obtain ⟨hx,a,ha,hr⟩ := v.small (hp.resolve_left hp₀)
  obtain ⟨c,hc⟩ := h.exchange
  obtain ⟨u,L,M,_,hL,hM,hl,hm⟩ := at_infinity (W:=W) t v.inj r v.total
    h.at_zero.1 h.at_zero.2 hc
  right
  rintro ⟨b,hb⟩
  have h₁ : L.eval a = b*M.eval a := by
    apply v.inj
    rw [_root_.map_mul,eval_lift,eval_lift,ha,hb,hL,hM,eval_mul,eval_mul,
      h.affine hp₀ hx hq₀]
    ring
  have h₂ := congrArg r h₁
  rw [_root_.map_mul,eval_lift,eval_lift,hr,eval_zero_map,eval_zero_map,hm,_root_.map_zero,
    mul_zero] at h₂
  exact hl h₂

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.Displays.preserves

end

/- BEGIN checksummed source: DotsKummerKernel.lean -/

/-! Red25a. The formal kernel cut out by the first projective
coordinate is an additive subgroup. The single symmetric identity
also covers doubling and points of order two. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve WeierstrassCurve.Affine.Point
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {W : WeierstrassCurve R} {E : Affine F}

theorem tri_sum {P Q : E.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P+Q ≠ 0) : tri E (xc P) (xc Q) (xc (P+Q)) = 0 := by
  obtain ⟨u,_,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h1 := yc_one hs
  unfold yc at h1
  rw [sym2x_eq (P:=P+Q),h1] at h
  cases P with
  | zero => exact (hp rfl).elim
  | some x y he =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b hf =>
      rw [addSubMap_sym2x_some_some he hf] at h
      let S := some x y he + some a b hf
      let D := some x y he - some a b hf
      have hc : u * (xc S * xc D) = low E x a := congrFun h 0
      have hb : u * (xc S * yc D + 1 * xc D) = mid E x a := congrFun h 1
      have ha : u * (1 * yc D) = (x-a)^2 := congrFun h 2
      change (x-a)^2 * (xc S)^2 - mid E x a * xc S + low E x a = 0
      rw [←ha,←hb,←hc]
      ring

def localSum (W : WeierstrassCurve R) (a b z : R) : R :=
  (a-b)^2*z^2 -
  (2*(a+b)+W.b₂*a*b+W.b₄*(a+b)*a*b+W.b₆*(a*b)^2)*z +
  (1-W.b₄*a*b-W.b₆*(a+b)*a*b-W.b₈*(a*b)^2)

theorem localSum_map (f : R →+* F) (a b z : R) :
    f (localSum W a b z) = localSum (W.map f) (f a) (f b) (f z) := by
  simp only [localSum,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,
    map_b₂,map_b₄,map_b₆,map_b₈]

theorem localSum_zero {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : tri E x y z = 0) : localSum E x⁻¹ y⁻¹ z = 0 := by
  have he : localSum E x⁻¹ y⁻¹ z = tri E x y z / (x*y)^2 := by
    unfold localSum tri mid low
    field_simp
    ring
  rw [he,hs,zero_div]

variable {t : R →+* F} {r : R →+* k}

theorem out_add (v : Place t r) {P Q : (W.map t).toAffine.Point}
    (hp : Out t P) (hq : Out t Q) : Out t (P+Q) := by
  by_cases hp₀ : P = 0
  · rwa [hp₀,zero_add]
  by_cases hq₀ : Q = 0
  · rwa [hq₀,add_zero]
  by_cases hs : P+Q=0
  · exact Or.inl hs
  obtain ⟨hx,a,ha,ha'⟩ := v.small (hp.resolve_left hp₀)
  obtain ⟨hy,b,hb,hb'⟩ := v.small (hq.resolve_left hq₀)
  right
  rintro ⟨z,hz⟩
  have hh : localSum W a b z = 0 := v.inj (by
    rw [localSum_map,ha,hb,hz,_root_.map_zero]
    exact localSum_zero hx hy (tri_sum hp₀ hq₀ hs))
  have hm := congrArg r hh
  rw [localSum_map,ha',hb',_root_.map_zero] at hm
  simpa [localSum] using hm

def kernel (v : Place t r) (W : WeierstrassCurve R) :
    AddSubgroup (W.map t).toAffine.Point where
  carrier := {P | Out t P}
  zero_mem' := Or.inl rfl
  add_mem' := out_add v
  neg_mem' := by
    intro P hp
    change Out t (-P)
    change Out t P at hp
    simpa only [Out,neg_eq_zero,xc_neg] using hp

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.out_add

end

/- BEGIN checksummed source: DotsKummerLift.lean -/

/-! Red25b. Polynomial specialization under a place. Lift the simultaneous
product over the entire geometric multiset, including multiplicities.
No separability or surjectivity of specialization is assumed. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k}

private theorem lift_all (t : R →+* F) (s : Multiset F)
    (h : ∀ x ∈ s, x ∈ Set.range t) :
    ∃ Q : R[X], Q.map t = (s.map (X - C ·)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @cons x s ih =>
    obtain ⟨a,ha⟩ := h x (Multiset.mem_cons_self ..)
    obtain ⟨Q,hQ⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    exact ⟨(X - C a) * Q,by rw [Polynomial.map_mul,Polynomial.map_sub,
      map_X,map_C,ha,hQ,Multiset.map_cons,Multiset.prod_cons]⟩

private theorem lift_outside (v : Place t r) (s : Multiset F)
    (h : ∀ x ∈ s, x ∉ Set.range t) :
    ∃ (Q : R[X]) (c : F), Q.eval 0 = 1 ∧ Q.map r = 1 ∧
       (s.map (X - C ·)).prod = C c * (Q.map t) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,1,by simp⟩
  | @cons x s ih =>
    obtain ⟨hx,a,ha,hr⟩ := v.small (h x (Multiset.mem_cons_self ..))
    obtain ⟨Q,c,hQ,hQ',he⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    refine ⟨(1-C a * X)*Q, -x*c, by simp [hQ], by simp [hQ',hr],?_⟩
    have hx' : (X - C x : F[X]) = C (-x) * (1 - C (x⁻¹) * X) := by
      rw [_root_.map_neg,mul_sub,mul_one,←mul_assoc,neg_mul,←_root_.map_mul,
        mul_inv_cancel₀ hx,_root_.map_one]
      ring
    rw [Multiset.map_cons,Multiset.prod_cons,he,hx',Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_one,Polynomial.map_mul,map_C,ha,map_X,_root_.map_mul]
    ring

variable [IsAlgClosed F]

theorem Place.exists_outside (v : Place t r) {p : R[X]} (hp : p.map r ≠ 0)
    (hc : r p.leadingCoeff = 0) :
    ∃ x : F, x ∉ Set.range t ∧ (p.map t).eval x = 0 := by
  have he := (IsAlgClosed.splits (p.map t)).eq_prod_roots
  by_contra hn
  have hh : ∀ x ∈ (p.map t).roots, x ∈ Set.range t := by
    intro x hx
    by_contra h
    exact hn ⟨x,h,isRoot_of_mem_roots hx⟩
  obtain ⟨Q,hQ⟩ := lift_all t _ hh
  have h : p = C p.leadingCoeff * Q := by
    apply Polynomial.map_injective t v.inj
    rw [Polynomial.map_mul,Polynomial.map_C,hQ,←leadingCoeff_map_of_injective v.inj]
    exact he
  apply hp
  rw [h,Polynomial.map_mul,Polynomial.map_C,hc,_root_.map_zero,zero_mul]

theorem Place.constant (v : Place t r) {p : R[X]}
    (h : ∀ x, (p.map t).eval x = 0 → x ∉ Set.range t) :
    p.map r = C (r (p.eval 0)) := by
  obtain ⟨Q,c,hQ,hQ',he⟩ := lift_outside v (p.map t).roots
    (fun x hx => h x (isRoot_of_mem_roots hx))
  have hf := (IsAlgClosed.splits (p.map t)).eq_prod_roots
  rw [he,←mul_assoc,←_root_.map_mul] at hf
  have hc := congrArg (eval (0:F)) hf
  rw [eval_zero_map,eval_mul,eval_C,eval_zero_map,hQ,_root_.map_one,mul_one] at hc
  have hp : p = C (p.eval 0) * Q := by
    apply Polynomial.map_injective t v.inj
    rw [Polynomial.map_mul,map_C,hc]
    exact hf
  conv => lhs; rw [hp,Polynomial.map_mul,map_C,hQ',mul_one]

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.Place.exists_outside
#print axioms DotsDivision.Kummer.Place.constant

end

/- BEGIN checksummed source: DotsKummerSaturate.lean -/

/-! Red25c. One genuine nonintegral q-torsion point exists by loss of
degree. Its two CM translates exhaust the characteristic-zero torsion.
Only a characteristic-zero action is used, never an endomorphism of
the special fibre or a hypothesis on the reduction of q-torsion. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve WeierstrassCurve.Affine.Point Polynomial
open scoped Classical

variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {W : WeierstrassCurve R}
  {q : ℕ} [Fact q.Prime] {u w : ℤ}

theorem pre_ne [IsAlgClosed k] [CharP k q] (E : Affine k) [E.IsElliptic]
    (hq : 2 < q) : E.preΨ' q ≠ 0 := by
  have h2 : (2:k) ≠ 0 := by
    intro h
    have h' : ((2:ℕ):k) = 0 := by simpa only [Nat.cast_ofNat] using h
    exact hq.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff k q 2).mp h'))
  have h4 : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero h2 h2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root E.Ψ₂Sq
    (natDegree_pos_iff_degree_pos.mp (E.natDegree_Ψ₂Sq_pos h4)).ne'
  rw [Ψ₂Sq_eq] at hx
  have hΔ : E.Δ ≠ 0 := E.coe_Δ' ▸ E.Δ'.ne_zero
  obtain ⟨y,h,ht⟩ := (isRoot_twoTorsionPolynomial_iff ⟨h2⟩ hΔ x).mp hx
  intro hz
  have hv : q • some x y h = 0 :=
    (root_iff hq (some_ne_zero h)).mp (by rw [hz,eval_zero])
  exact small_ne (some_ne_zero h) hv 2 (by decide) hq (by rw [two_nsmul,ht])

variable [CharZero F] {A : Type*} [AddCommGroup A]

theorem saturate (v : Place t r) (hq : 2 < q)
    (j : A →+ (W.map t).toAffine.Point) (hj : Function.Injective j)
    (T : A →+ A) (hn : DotsCM.IrreducibleAt u w q)
    {a : A} (ha : a ≠ 0) (hz : q • a = 0)
    (ht : T (T a) = u • a + w • T a) (h₀ : Out t (j a)) (h₁ : Out t (j (T a)))
    {P : (W.map t).toAffine.Point} (hp : q • P = 0) : Out t P := by
  let e : Fin (q^2) ≃ ZMod q × ZMod q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,pow_two])
  have hi := hj.comp ((DotsCM.independent T ht hn ha hz).comp e.injective)
  have hh : ∀ i, q • j (DotsCM.pair T hz (e i)) = 0 := by
    intro i
    rw [←_root_.map_nsmul,DotsCM.pair_torsion,_root_.map_zero]
  obtain ⟨i,he⟩ := exhausted hq _ hi hh hp
  have aux : ∀ z, Out t (j (DotsCM.pair T hz z)) := by
    rintro ⟨x,y⟩
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
    rw [DotsCM.pair_cast,_root_.map_add,_root_.map_zsmul,_root_.map_zsmul]
    exact (kernel v W).add_mem ((kernel v W).zsmul_mem h₀ m) ((kernel v W).zsmul_mem h₁ n)
  rw [←he]
  exact aux (e i)

variable [IsAlgClosed F] [IsAlgClosed k] [CharP k q]
    [(W.map t).IsElliptic] [(W.map r).IsElliptic]

theorem first_out (v : Place t r) (W : WeierstrassCurve R)
    [(W.map t).IsElliptic] [(W.map r).IsElliptic] (hq : 2 < q) :
    ∃ P : (W.map t).toAffine.Point, P ≠ 0 ∧ q • P = 0 ∧ Out t P := by
  have hn : (W.preΨ' q).map r ≠ 0 := by
    rw [←map_preΨ']
    exact pre_ne (W.map r).toAffine hq
  have hq₀ : (q:R) ≠ 0 := by
    intro he
    have h := congrArg t he
    rw [_root_.map_natCast,_root_.map_zero] at h
    exact Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero h
  have ho : ¬Even q := Nat.not_even_iff_odd.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  have hc : r (W.preΨ' q).leadingCoeff = 0 := by
    rw [W.leadingCoeff_preΨ' hq₀,ite_eq_right ho,_root_.map_natCast,CharP.cast_eq_zero k q]
  obtain ⟨x,hx,he⟩ := v.exists_outside hn hc
  rw [←map_preΨ'] at he
  obtain ⟨y,hy⟩ := above (W.map t).toAffine (by norm_num) x
  exact ⟨some x y hy,some_ne_zero hy,(root_iff hq (some_ne_zero hy)).mp he,Or.inr hx⟩

theorem all_of_display (v : Place t r) (hq : 2 < q)
    {T : (W.map t).toAffine.Point →+ (W.map t).toAffine.Point}
    {n : ℕ} {L M : F[X]} (h : Displays T n L M)
    (ht : ∀ P, q • P = 0 → T (T P) = u • P + w • T P)
    (hn : DotsCM.IrreducibleAt u w q)
    {P : (W.map t).toAffine.Point} (hp : q • P = 0) : Out t P := by
  obtain ⟨a,ha,hz,h₀⟩ := first_out v W hq
  exact saturate (W:=W) v hq (AddMonoidHom.id _) (fun _ _ he => he) T hn ha hz
    (ht a hz) h₀ (Displays.preserves (W:=W) v h h₀) hp

theorem all_of_chart (v : Place t r) (hq : 2 < q)
    [Fintype A] (hA : Fintype.card A = q^2)
    (j : A →+ (W.map t).toAffine.Point) (hj : Function.Injective j)
    (hz : ∀ a, q • j a = 0) (T : A →+ A)
    (ht : ∀ a, T (T a) = u • a + w • T a)
    (hn : DotsCM.IrreducibleAt u w q)
    (hk : ∀ a, Out t (j a) → Out t (j (T a)))
    {P : (W.map t).toAffine.Point} (hp : q • P = 0) : Out t P := by
  let e : Fin (q^2) ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hA])
  obtain ⟨Q,hQ,hqQ,ho⟩ := first_out v W hq
  obtain ⟨i,hi⟩ := exhausted hq (j ∘ e) (hj.comp e.injective) (fun l => hz (e l)) hqQ
  change j (e i) = Q at hi
  rw [←hi] at hQ ho
  have ha : e i ≠ 0 := fun h => hQ (by rw [h,_root_.map_zero])
  have he : q • e i = 0 := hj (by rw [_root_.map_nsmul,hz,_root_.map_zero])
  exact saturate v hq j hj T hn ha he (ht _) ho (hk _ ho) hp

theorem residue (v : Place t r) (hq : 2 < q)
    (h : ∀ P : (W.map t).toAffine.Point, q • P = 0 → Out t P) :
    ∃ c : k, c ≠ 0 ∧ (W.map r).preΨ' q = C c := by
  have he : (W.map r).preΨ' q = C (r ((W.preΨ' q).eval 0)) := by
    rw [map_preΨ']
    apply v.constant
    intro x hx
    rw [←map_preΨ'] at hx
    obtain ⟨y,hy⟩ := above (W.map t).toAffine (by norm_num) x
    have hp := some_ne_zero hy
    exact (h _ ((root_iff hq hp).mp hx)).resolve_left hp
  refine ⟨_,?_,he⟩
  intro hc
  apply pre_ne (W.map r).toAffine hq
  change (W.map r).preΨ' q = 0
  rw [he,hc,_root_.map_zero]

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.first_out
#print axioms DotsDivision.Kummer.all_of_display
#print axioms DotsDivision.Kummer.all_of_chart
#print axioms DotsDivision.Kummer.residue

end

/- BEGIN checksummed source: DotsKummerOdd.lean -/

/-! Red25d. The x-coordinate of any nonidentity odd torsion point of
order prime to the residue characteristic is integral. No exceptional
set depending on the order is introduced. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve Polynomial Finset
open scoped Classical

variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {W : WeierstrassCurve R}

theorem integral_root (v : Place t r) {p : R[X]} (hc : r p.leadingCoeff ≠ 0)
    {x : F} (he : (p.map t).eval x = 0) : x ∈ Set.range t := by
  by_contra h
  obtain ⟨h₀,a,ha,hr⟩ := v.small h
  let n := p.natDegree
  let g (i : ℕ) := p.coeff i * a^(n-i)
  have hs : ∑ i ∈ range (n+1), g i = 0 := by
    apply v.inj
    rw [_root_.map_sum,_root_.map_zero]
    calc
      _ = (p.map t).eval x * (x⁻¹)^n := by
        rw [eval_map,eval₂_eq_sum_range,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have he' : x^n = x^i * x^(n-i) := by rw [←pow_add,Nat.add_sub_of_le hi']
        unfold g
        rw [_root_.map_mul,_root_.map_pow,ha,inv_pow,inv_pow,he']
        field_simp
      _ = 0 := by rw [he,zero_mul]
  have hs' := congrArg r hs
  rw [_root_.map_sum,_root_.map_zero,sum_range_succ,
    sum_eq_zero (show ∀ i ∈ range n, r (g i) = 0 from by
      intro i hi
      simp only [g,_root_.map_mul,_root_.map_pow,hr,
        zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne',mul_zero]),zero_add] at hs'
  apply hc
  change r (p.coeff n) = 0
  simpa only [g,tsub_self,pow_zero,mul_one] using hs'

theorem integral_odd_x {q : ℕ} [CharP k q] (v : Place t r)
    {N : ℕ} (ho : Odd N) (hn : ¬q ∣ N)
    {P : (W.map t).toAffine.Point} (hp : P ≠ 0) (ht : N • P = 0) :
    xc P ∈ Set.range t := by
  let d := addOrderOf P
  have hd : d ∣ N := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  have hdo := Odd.of_dvd_nat ho hd
  have hd₁ : d ≠ 1 := by
    intro he
    have he' : d • P = 0 := addOrderOf_nsmul_eq_zero P
    rw [he,one_smul] at he'
    exact hp he'
  have hdt : 2 < d := by obtain ⟨m,hm⟩ := hdo; omega
  have he : ((W.map t).preΨ' d).eval (xc P) = 0 :=
    exact_root hdt (addOrderOf_nsmul_eq_zero P) (by
      intro i hi hlt hz
      exact hlt.not_ge (Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)))
  have hd' : (d:k) ≠ 0 :=
    fun hz => hn (dvd_trans ((CharP.cast_eq_zero_iff k q d).mp hz) hd)
  have hd₀ : (d:R) ≠ 0 := by
    intro hz
    exact hd' (by simpa only [_root_.map_natCast,_root_.map_zero] using congrArg r hz)
  rw [map_preΨ'] at he
  refine integral_root v ?_ he
  rw [W.leadingCoeff_preΨ' hd₀,ite_eq_right (Nat.not_even_iff_odd.mpr hdo),_root_.map_natCast]
  exact hd'

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.integral_odd_x

end

/- BEGIN checksummed source: DotsKummerDeep.lean -/

/-! Red26a. Every depth of the formal kernel is additive.
Depth d means v(1/x) ≥ -v(d), interpreted by divisibility only.
No valuation scale, discrete uniformizer, or non-ramification is used. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {W : WeierstrassCurve R} {E : Affine F}

def Deep (t : R →+* F) (d : F) (P : E.Point) : Prop :=
  Out t P ∧ (P = 0 ∨ d / xc P ∈ Set.range t)

theorem deep_zero (t : R →+* F) (d : F) : Deep t d (0 : E.Point) :=
  ⟨Or.inl rfl,Or.inl rfl⟩

theorem deep_self (v : Place t r) {P : E.Point} (h : Out t P) : Deep t (xc P) P := by
  refine ⟨h,?_⟩
  by_cases hp : P = 0
  · exact Or.inl hp
  exact Or.inr ⟨1,by rw [div_self (v.small (h.resolve_left hp)).1,map_one]⟩

private def scaled (W : WeierstrassCurve R) (a b i j : R) : R :=
  (i-j)^2 - (2*(i+j)+W.b₂*i*b+W.b₄*(i+j)*a*b+W.b₆*i*a*b^2)
    + (1-W.b₄*a*b-W.b₆*(a+b)*a*b-W.b₈*(a*b)^2)

private theorem scaled_map (f : R →+* F) (a b i j : R) :
    f (scaled W a b i j) = scaled (W.map f) (f a) (f b) (f i) (f j) := by
  simp only [scaled,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,
    map_b₂,map_b₄,map_b₆,map_b₈]

private theorem scaled_eq (a b z : F) :
    scaled E a b (a*z) (b*z) = localSum E a b z := by
  unfold scaled localSum
  ring

theorem deep_add (v : Place t r) {d : F} {P Q : (W.map t).toAffine.Point}
    (hp : Deep t d P) (hq : Deep t d Q) : Deep t d (P + Q) := by
  by_cases hp₀ : P = 0
  · rwa [hp₀,zero_add]
  by_cases hq₀ : Q = 0
  · rwa [hq₀,add_zero]
  by_cases hs : P + Q = 0
  · rw [hs]; exact deep_zero t d
  refine ⟨out_add v hp.1 hq.1,Or.inr ?_⟩
  by_contra hn
  obtain ⟨hx,a,ha,ha'⟩ := v.small (hp.1.resolve_left hp₀)
  obtain ⟨hy,b,hb,hb'⟩ := v.small (hq.1.resolve_left hq₀)
  obtain ⟨i,hi⟩ := hp.2.resolve_left hp₀
  obtain ⟨j,hj⟩ := hq.2.resolve_left hq₀
  obtain ⟨hw,c,hc,hc'⟩ := v.small hn
  have hd : d ≠ 0 := fun h => hw (by rw [h,zero_div])
  have hi' : t (i*c) = t a * xc (P+Q) := by
    rw [map_mul,hi,hc,ha,inv_div]
    field_simp
  have hj' : t (j*c) = t b * xc (P+Q) := by
    rw [map_mul,hj,hc,hb,inv_div]
    field_simp
  have he : scaled W a b (i*c) (j*c) = 0 := v.inj (by
    rw [scaled_map,hi',hj',scaled_eq,ha,hb,map_zero]
    exact localSum_zero hx hy (tri_sum hp₀ hq₀ hs))
  have hl := congrArg r he
  rw [scaled_map,map_mul,map_mul,hc',ha',hb',map_zero] at hl
  simpa [scaled] using hl

def deepKernel (v : Place t r) (W : WeierstrassCurve R) (d : F) :
    AddSubgroup (W.map t).toAffine.Point where
  carrier := {P | Deep t d P}
  zero_mem' := deep_zero t d
  add_mem' := deep_add v
  neg_mem' := by
    intro P hp
    change Deep t d (-P)
    change Deep t d P at hp
    simpa only [Deep,Out,neg_eq_zero,xc_neg] using hp

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.deep_add

end

/- BEGIN checksummed source: DotsKummerUniform.lean -/

/-! Red26b. Equality of all the depths, from the image of each
starting point (not just a single distinguished generator). -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve Polynomial
open scoped Classical

variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {W : WeierstrassCurve R}
  {q : ℕ} [Fact q.Prime] {u w : ℤ} [CharZero F]
  {A : Type*} [AddCommGroup A]

def Uniform (t : R →+* F) (W : WeierstrassCurve R) (q : ℕ) : Prop :=
  (∀ P : (W.map t).toAffine.Point, q • P = 0 → Out t P) ∧
   ∀ P Q : (W.map t).toAffine.Point, P ≠ 0 → Q ≠ 0 →
    q • P = 0 → q • Q = 0 → xc P / xc Q ∈ Set.range t

private theorem spread (v : Place t r) (hq : 2 < q)
    (j : A →+ (W.map t).toAffine.Point) (hj : Function.Injective j)
    (T : A →+ A) (hn : DotsCM.IrreducibleAt u w q)
    {a : A} (ha : a ≠ 0) (hz : q • a = 0)
    (d : F) (ht : T (T a) = u • a + w • T a) (h₀ : Deep t d (j a)) (h₁ : Deep t d (j (T a)))
    {P : (W.map t).toAffine.Point} (hp : q • P = 0) : Deep t d P := by
  let e : Fin (q^2) ≃ ZMod q × ZMod q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,pow_two])
  have hi := hj.comp ((DotsCM.independent T ht hn ha hz).comp e.injective)
  have hh : ∀ i, q • j (DotsCM.pair T hz (e i)) = 0 := by
    intro i
    rw [←_root_.map_nsmul,DotsCM.pair_torsion,_root_.map_zero]
  obtain ⟨i,he⟩ := exhausted hq _ hi hh hp
  have aux : ∀ z, Deep t d (j (DotsCM.pair T hz z)) := by
    rintro ⟨x,y⟩
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
    rw [DotsCM.pair_cast,_root_.map_add,_root_.map_zsmul,_root_.map_zsmul]
    exact (deepKernel v W d).add_mem ((deepKernel v W d).zsmul_mem h₀ m) ((deepKernel v W d).zsmul_mem h₁ n)
  rw [←he]
  exact aux (e i)

variable [IsAlgClosed F] [(W.map t).IsElliptic] [(W.map r).IsElliptic]

theorem Displays.deep (v : Place t r)
    {T : (W.map t).toAffine.Point →+ (W.map t).toAffine.Point}
    {n : ℕ} {A B : F[X]} (h : Displays T n A B)
    {P : (W.map t).toAffine.Point} (hp : Out t P) :
    Deep t (xc P) (T P) := by
  by_cases hp₀ : P = 0
  · rw [hp₀,_root_.map_zero]; exact deep_zero t _
  by_cases hq₀ : T P = 0
  · rw [hq₀]; exact deep_zero t _
  have hq := Displays.preserves (W:=W) v h hp
  refine ⟨hq,Or.inr ?_⟩
  obtain ⟨hx,a,ha,hr⟩ := v.small (hp.resolve_left hp₀)
  have hy := (v.small (hq.resolve_left hq₀)).1
  obtain ⟨c,hc⟩ := h.exchange
  obtain ⟨u,L,M,_,hL,hM,hl,hm⟩ := at_infinity (W:=W) t v.inj r v.total
    h.at_zero.1 h.at_zero.2 hc
  obtain ⟨N,hn⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero M).trans hm)
  have he : t (L.eval a) = xc (T P) * (t a * t (N.eval a)) := by
    have hm' : t a * t (N.eval a) = t (M.eval a) := by
      rw [hn,eval_mul,eval_X,_root_.map_mul]
    rw [hm',eval_lift,eval_lift,ha,hL,hM,eval_mul,eval_mul,h.affine hp₀ hx hq₀]
    ring
  have h₀ : r (L.eval a) ≠ 0 := by rw [eval_lift,hr,eval_zero_map]; exact hl
  have h₁ : t (L.eval a) ≠ 0 := by
    intro h'
    exact h₀ (by rw [v.inj (h'.trans (_root_.map_zero t).symm),_root_.map_zero])
  obtain ⟨b,hb⟩ := v.units _ h₀
  refine ⟨N.eval a * b,?_⟩
  rw [_root_.map_mul,hb,←div_eq_mul_inv,div_eq_div_iff h₁ hy,he,ha]
  field_simp

variable [IsAlgClosed k] [CharP k q]

theorem uniform_display (v : Place t r) (hq : 2 < q)
    {T : (W.map t).toAffine.Point →+ (W.map t).toAffine.Point}
    {n : ℕ} {L M : F[X]} (h : Displays T n L M)
    (ht : ∀ P, q • P = 0 → T (T P) = u • P + w • T P)
    (hn : DotsCM.IrreducibleAt u w q) : Uniform t W q := by
  have ho : ∀ P : (W.map t).toAffine.Point, q • P = 0 → Out t P :=
    fun _ hz => all_of_display v hq h ht hn hz
  refine ⟨ho,?_⟩
  intro P Q hp hQ hz hq'
  have hd := spread (W:=W) v hq (AddMonoidHom.id _) (fun _ _ he => he)
    T hn hp hz (xc P) (ht P hz) (deep_self v (ho P hz))
    (Displays.deep (W:=W) v h (ho P hz)) hq'
  exact hd.2.resolve_left hQ

theorem uniform_chart (v : Place t r) (hq : 2 < q)
    [Fintype A] (hA : Fintype.card A = q^2)
    (j : A →+ (W.map t).toAffine.Point) (hj : Function.Injective j)
    (hz : ∀ a, q • j a = 0) (T : A →+ A)
    (ht : ∀ a, T (T a) = u • a + w • T a)
    (hn : DotsCM.IrreducibleAt u w q)
    (hk : ∀ a, Out t (j a) → Deep t (xc (j a)) (j (T a))) : Uniform t W q := by
  have ho : ∀ P : (W.map t).toAffine.Point, q • P = 0 → Out t P :=
    fun _ hP => all_of_chart v hq hA j hj hz T ht hn (fun a ha => (hk a ha).1) hP
  refine ⟨ho,?_⟩
  intro P Q hp hQ hP hq'
  let e : Fin (q^2) ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hA])
  obtain ⟨i,hi⟩ := exhausted hq (j ∘ e) (hj.comp e.injective) (fun l => hz (e l)) hP
  change j (e i) = P at hi
  subst P
  have ha : e i ≠ 0 := fun h => hp (by rw [h,_root_.map_zero])
  have he : q • e i = 0 := hj (by rw [_root_.map_nsmul,hz,_root_.map_zero])
  have hd := spread v hq j hj T hn ha he (xc (j (e i))) (ht _)
    (deep_self v (ho _ hP)) (hk _ (ho _ hP)) hq'
  exact hd.2.resolve_left hQ

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.Displays.deep
#print axioms DotsDivision.Kummer.uniform_display
#print axioms DotsDivision.Kummer.uniform_chart

end

/- BEGIN checksummed source: DotsKummerMultiset.lean -/

/-! Red26c. A whole multiset of roots, not a list of distinct roots.
All powers are read through the same place. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open Polynomial
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {x y : F}

def Reg (t : R →+* F) (r : R →+* k) (x : F) : Prop :=
  ∃ a : R, t a = x ∧ r a ≠ 0

theorem Reg.one (t : R →+* F) (r : R →+* k) : Reg t r 1 :=
  ⟨1,_root_.map_one _,by rw [_root_.map_one];exact one_ne_zero⟩

theorem Reg.ne (h : Reg t r x) (v : Place t r) : x ≠ 0 := by
  obtain ⟨a,ha,hr⟩ := h
  intro he
  exact hr (by rw [v.inj ((ha.trans he).trans (_root_.map_zero t).symm),_root_.map_zero])

theorem Reg.neg (h : Reg t r x) : Reg t r (-x) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨-a,_root_.map_neg _ _,by rw [_root_.map_neg];exact neg_ne_zero.mpr ha⟩

theorem Reg.mul (h : Reg t r x) (g : Reg t r y) : Reg t r (x*y) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := g
  exact ⟨a*b,_root_.map_mul _ _ _,by rw [_root_.map_mul];exact mul_ne_zero ha hb⟩

theorem reg_of_both (v : Place t r) (hx : x ≠ 0)
    (h : x ∈ Set.range t) (g : x⁻¹ ∈ Set.range t) : Reg t r x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have he : a*b=1 := v.inj (by rw [_root_.map_mul,ha,hb,mul_inv_cancel₀ hx,_root_.map_one])
  exact ⟨a,ha,fun hz => (show (0:k) ≠ 1 from zero_ne_one) (by
    simpa only [_root_.map_mul,hz,zero_mul,_root_.map_one] using congrArg r he)⟩

theorem Reg.inv (h : Reg t r x) (v : Place t r) : Reg t r x⁻¹ := by
  obtain ⟨a,ha,hr⟩ := h
  apply reg_of_both v (inv_ne_zero (Reg.ne ⟨a,ha,hr⟩ v))
  · rw [←ha]; exact v.units _ hr
  · rw [inv_inv]; exact ⟨_,ha⟩

theorem Reg.div (h : Reg t r x) (g : Reg t r y) (v : Place t r) : Reg t r (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (g.inv v)

theorem Reg.of_power (v : Place t r) {n : ℕ} (hn : 0<n)
    (h : Reg t r (x^n)) : Reg t r x := by
  have aux {z : F} (hz : z ∈ Set.range t) (hu : Reg t r (z^n)) : Reg t r z := by
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb,hr⟩ := hu
    have he : b = a^n := v.inj (by rw [hb,_root_.map_pow,ha])
    exact ⟨a,ha,fun hh => hr (by rw [he,_root_.map_pow,hh,zero_pow hn.ne'])⟩
  rcases v.total x with hx | hx
  · exact aux hx h
  · simpa only [inv_inv] using (aux hx (by rw [inv_pow]; exact h.inv v)).inv v

theorem Reg.product {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, Reg t r (f i)) : Reg t r (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Reg.one t r
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem reg_product (s : Multiset F)
    (h : ∀ y ∈ s, Reg t r (y/x)) :
    Reg t r ((s.map ((0:F) - ·)).prod / x^s.card) := by
  induction s using Multiset.induction_on with
  | empty => simpa using Reg.one t r
  | @cons y s ih =>
    have hy := (h y (Multiset.mem_cons_self ..)).neg
    have hs := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons,Multiset.prod_cons,zero_sub,Multiset.card_cons,pow_succ',
        mul_div_mul_comm,neg_div]
    exact hy.mul hs

theorem slope [IsAlgClosed F] (v : Place t r) {p : F[X]} {c : F}
    (hx : x ≠ 0) (hl : p.leadingCoeff = c) (hc : Reg t r (p.eval 0))
    (h : ∀ y, p.eval y = 0 → Reg t r (y/x)) :
    Reg t r ((x⁻¹)^p.natDegree / c) := by
  have hs := IsAlgClosed.splits p
  have hf := hs.eval_eq_prod_roots 0
  rw [hl] at hf
  have h₀ := hc.ne v
  rw [hf] at h₀
  obtain ⟨hc',hm⟩ := mul_ne_zero_iff.mp h₀
  have hu := (reg_product p.roots (fun y hy => h y (isRoot_of_mem_roots hy))).div hc v
  rw [hf,←hs.natDegree_eq_card_roots] at hu
  convert hu using 1
  rw [inv_pow]
  field_simp

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.slope

end

/- BEGIN checksummed source: DotsKummerParameter.lean -/

/-! Red26d. A genuine cyclic line invariant with depth exactly 1/(q+1)
in units of q, even in the absence of any chosen uniformizer of the
coefficient field. The polynomial uses all multiplicities; the line
uses just the (q-1)/2 distinct x-coordinates. -/
set_option autoImplicit false
noncomputable section
namespace DotsDivision.Kummer
open WeierstrassCurve Polynomial Finset
open scoped Classical
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
  {t : R →+* F} {r : R →+* k} {W : WeierstrassCurve R}
  {q : ℕ} [Fact q.Prime] {E : Affine F}

def param (q : ℕ) (P : E.Point) : F := ∏ x ∈ lineX q P, x⁻¹

theorem param_fixed (P : E.Point) (g : F →+* F)
    (h : ∀ x ∈ lineX q P, g x ∈ lineX q P) :
    g (param q P) = param q P := by
  have he : (lineX q P).image g = lineX q P := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr h
    · exact (card_image_of_injective _ g.injective).symm.le
  unfold param
  rw [_root_.map_prod]
  simp_rw [map_inv₀]
  simpa only [he] using
    (prod_image (s:=lineX q P) (g:=g) (f:=fun x : F => x⁻¹) g.injective.injOn).symm

theorem param_stable {P : E.Point} (hp : P ≠ 0) (hz : q • P = 0)
    (g : F →+* F) {n : ℕ} (hn : n • P ≠ 0)
    (hg : ∀ i : ℕ, i • P ≠ 0 → g (xc (i • P)) = xc (i • (n • P))) :
    g (param q P) = param q P := by
  apply param_fixed
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' : i < q/2 := mem_range.mp hi
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have ht : q • (n • P) = 0 := by rw [smul_comm,hz,smul_zero]
  have he := small_ne hn ht (i+1) (by omega) (by omega)
  rw [hg _ (small_ne hp hz _ (by omega) (by omega)),←mul_smul]
  exact line_mem hz _ (by rw [mul_smul]; exact he)

variable [CharZero F] [IsAlgClosed F] [IsAlgClosed k] [CharP k q]
    [(W.map t).IsElliptic] [(W.map r).IsElliptic]

theorem inverse_slope (v : Place t r) (hq : 2 < q) (h : Uniform t W q)
    (x : F) (hx : ((W.map t).preΨ' q).eval x = 0) :
    Reg t r ((x⁻¹)^((q^2-1)/2)/(q:F)) := by
  obtain ⟨y,hy⟩ := above (W.map t).toAffine (by norm_num) x
  have hp := Affine.Point.some_ne_zero hy
  have ht := (root_iff hq hp).mp hx
  have h₀ : x ≠ 0 := (v.small ((h.1 _ ht).resolve_left hp)).1
  obtain ⟨c,hc,hr⟩ := residue v hq h.1
  have hu : Reg t r (((W.map t).preΨ' q).eval 0) := by
    refine ⟨(W.preΨ' q).eval 0,?_,?_⟩
    · rw [map_preΨ',eval_zero_map]
    · rw [←eval_zero_map,←map_preΨ',hr,eval_C]; exact hc
  have hq₀ : (q:F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have ho : ¬Even q := Nat.not_even_iff_odd.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  have hd := (W.map t).natDegree_preΨ' hq₀
  have hl := (W.map t).leadingCoeff_preΨ' hq₀
  rw [ite_eq_right ho] at hl hd
  rw [←hd]
  refine slope v h₀ hl hu ?_
  intro z hz
  obtain ⟨b,hb⟩ := above (W.map t).toAffine (by norm_num) z
  have hp' := Affine.Point.some_ne_zero hb
  have ht' := (root_iff hq hp').mp hz
  have h₀' : z ≠ 0 := (v.small ((h.1 _ ht').resolve_left hp')).1
  apply reg_of_both v (div_ne_zero h₀' h₀)
  · exact h.2 _ _ hp' hp ht' ht
  · rw [inv_div]; exact h.2 _ _ hp hp' ht ht'

theorem parameter (v : Place t r) (hq : 2 < q) (h : Uniform t W q)
    {P : (W.map t).toAffine.Point} (hp : P ≠ 0) (hz : q • P = 0) :
    Reg t r ((param q P)^(q+1)/(q:F)) := by
  have hcard := line_card hq hp hz
  have hn : (q^2-1)/2 = (q+1)*(lineX q P).card := by
    have hh : q^2 = 2*((q+1)*(lineX q P).card)+1 := by
      exact (show ∀ j d : ℕ, 2*j+1=d → d^2=2*((d+1)*j)+1 from by
        intro j d he; rw [←he]; ring) _ _ hcard
    omega
  have hu := Reg.product (lineX q P) (fun x => (x⁻¹)^((q^2-1)/2)/(q:F))
    (fun x hx => inverse_slope v hq h x (line_root hq hp hz x hx))
  apply Reg.of_power v (n:=(lineX q P).card) (by omega)
  simp only [div_eq_mul_inv,prod_mul_distrib,prod_const,Finset.prod_pow,hn,pow_mul] at hu
  rw [param,div_eq_mul_inv,mul_pow]
  exact hu

end DotsDivision.Kummer
#print axioms DotsDivision.Kummer.inverse_slope
#print axioms DotsDivision.Kummer.parameter
#print axioms DotsDivision.Kummer.param_stable

end
