import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Integral relations obtained from the two-variable socle

Continuous cohomology is not replaced by a finite group here. The argument
works on the group of strict cocycles, of arbitrary cardinality. We only
use the exponent and the nilpotence of t. All integer coefficients can be
read using the characters on the original group.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Dual
open scoped Classical
abbrev Circle := AddCircle (1:ℚ)
abbrev Char (M : Type) [AddCommGroup M] := M →+ Circle

variable {M W : Type} [AddCommGroup M] [AddCommGroup W] {J : Type}

theorem extend (f : M →+ W) (hf : Function.Injective f) (l : Char M) :
    ∃ g : Char W, ∀ x, g (f x)=l x := by
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible Circle).extension_property_addMonoidHom f hf l
  exact ⟨g, fun x => DFunLike.congr_fun hg x⟩

theorem descend (f : M →+ W) (l : Char M) (hf : ∀ x, f x=0 → l x=0) :
    ∃ g : Char W, ∀ x, g (f x)=l x := by
  let v (w : f.range) := w.property.choose
  have hv (w : f.range) : f (v w)=w.val := w.property.choose_spec
  have same (x y : M) (e : f x=f y) : l x=l y :=
    sub_eq_zero.mp ((map_sub l _ _).symm.trans (hf _ ((map_sub f _ _).trans
      (sub_eq_zero.mpr e))))
  let a : Char f.range := {
    toFun w := l (v w)
    map_zero' := (same (v 0) 0 ((hv 0).trans (map_zero f).symm)).trans (map_zero l)
    map_add' w y := (same (v (w+y)) (v w+v y) (by rw [hv,map_add,hv,hv];rfl)).trans (map_add l (v w) (v y)) }
  obtain ⟨g,hg⟩ := extend f.range.subtype Subtype.val_injective a
  refine ⟨g,fun x => (hg ⟨f x,x,rfl⟩).trans ?_⟩
  exact same (v ⟨f x,x,rfl⟩) x (hv _)

/-- The n-torsion of the character target is cyclic. -/
theorem circle_generator {n : ℕ} (hn : 0 < n) (x : Circle) (hx : n • x=0) :
    ∃ a : ℕ, a • ((↑((1:ℚ)/n)):Circle)=x := by
  let : Fact ((0:ℚ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨a,_,ha⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
  rw [AddCircle.natCast_div_mul_eq_nsmul] at ha
  exact ⟨a,ha⟩

theorem circle_scalar {n : ℕ} (hn : 0 < n) (f : Char Circle) :
    ∃ d : ℕ, ∀ x : Circle, n • x=0 → f x=d • x := by
  let : Fact ((0:ℚ) < 1) := ⟨zero_lt_one⟩
  let e : Circle := ↑((1:ℚ)/n)
  have he : n • e=0 := (AddCircle.addOrderOf_period_div (p:=(1:ℚ)) hn) ▸
    addOrderOf_nsmul_eq_zero e
  obtain ⟨d,hd⟩ := circle_generator hn (f e) (by rw [←map_nsmul,he,map_zero])
  refine ⟨d,fun x hx => ?_⟩
  obtain ⟨a,rfl⟩ := circle_generator hn x hx
  change f (a • e)=d • (a • e)
  rw [map_nsmul,←show d • e=f e from hd,smul_comm]

/-- On a subgroup killed by n, coordinates of an additive embedding into
a power of the rational circle generate its entire dual. -/
theorem expand [Fintype J] {n : ℕ} (hn : 0 < n) (kill : ∀ x : M, n • x=0)
    (f : M →+ (J → Circle)) (hf : Function.Injective f) (l : Char M) :
    ∃ d : J → ℕ, ∀ x, l x=∑ j, d j • f x j := by
  obtain ⟨g,hg⟩ := extend f hf l
  let single (j : J) : Char Circle := {
    toFun x := g (Pi.single j x)
    map_zero' := by simp
    map_add' x y := by rw [Pi.single_add,map_add] }
  choose d hd using fun j => circle_scalar hn (single j)
  refine ⟨d,fun x => ?_⟩
  have same : (∑ j, Pi.single j (f x j))=f x := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (f x)
  calc
    l x = g (∑ j, Pi.single j (f x j)) := by rw [same,hg]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply hd j
      exact congrFun ((map_nsmul f n x).symm.trans
        ((congrArg f (kill x)).trans f.map_zero)) j

variable (T : Module.End ℤ M) (l : J → Char M) {a b : ℕ}

/-- Detect on the joint kernel of 2 and t, not on a postulated quotient. -/
def Sees : Prop :=
  ∀ x : M, (2:ℕ) • x=0 → T x=0 → (∀ j, l j x=0) → x=0

def probes (b : ℕ) : M →+ (J × Fin b → Circle) where
  toFun x q := l q.1 ((T^q.2.val) x)
  map_zero' := by funext q; simp
  map_add' x y := by funext q; simp

theorem probes_injective (h : Sees T l) (h2 : ∀ x : M, (2:ℕ)^a • x=0)
    (ht : T^b=0) : Function.Injective (probes T l b) := by
  have step (x : M) (hx : T x=0) (hl : ∀ j, l j x=0) : x=0 := by
    suffices aux : ∀ (i:ℕ), ∀ y : M, (2:ℕ)^i • y=0 → T y=0 → (∀ j, l j y=0) → y=0 from
      aux a x (h2 x) hx hl
    intro i
    induction i with
    | zero => intro y h₀ _ _;simpa using h₀
    | succ i ih =>
      intro y hy hh hly
      exact h y (ih _ (by rw [←mul_smul,←pow_succ];exact hy)
        (by rw [map_nsmul,hh,smul_zero]) (fun j => by rw [map_nsmul,hly,smul_zero])) hh hly
  apply (injective_iff_map_eq_zero _).mpr
  intro x he
  have aux (i : ℕ) (hi : i ≤ b) : (T^(b-i)) x=0 := by
    induction i with
    | zero => rw [Nat.sub_zero,ht];rfl
    | succ i ih =>
      apply step
      · rw [←mul_apply_eq_comp T,←pow_succ',show b-(i+1)+1=b-i by omega]
        exact ih (by omega)
      exact fun j => congrFun he (j,⟨b-(i+1),by omega⟩)
  simpa using aux b le_rfl

/-- Coefficients are evaluated on the actual d generators and their
t-translates. No projectivity of the dual over a group ring is assumed. -/
def read [Fintype J] (b : ℕ) (r : J × Fin b → ℕ) (x : M) :=
  ∑ q, r q • l q.1 ((T^q.2.val) x)

/-- Direct finite-level version of lifting a Nakayama basis. -/
theorem span [Fintype J] (h : Sees T l) (h2 : ∀ x : M, (2:ℕ)^a • x=0)
    (ht : T^b=0) (f : Char M) :
    ∃ d : J × Fin b → ℕ, ∀ x, f x=read T l b d x :=
  expand (pow_pos (by decide : 0 < (2:ℕ)) a) h2 _ (probes_injective T l h h2 ht) f

theorem split (f : Char M) (hf : ∀ x, (2:ℕ) • x=0 → T x=0 → f x=0) :
    ∃ g k : Char M, ∀ x, f x=(2:ℕ) • g x+k (T x) := by
  let h : M →+ (M × M) := ((2:ℕ) • AddMonoidHom.id M).prod T.toAddMonoidHom
  obtain ⟨v,hv⟩ := descend h f (fun x hx => hf x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  let g : Char M := {
    toFun x := v (x,0)
    map_zero' := v.map_zero
    map_add' x y := by rw [←map_add,Prod.mk_add_mk,zero_add]}
  let k : Char M := {
    toFun x := v (0,x)
    map_zero' := v.map_zero
    map_add' x y := by rw [←map_add,Prod.mk_add_mk,zero_add]}
  refine ⟨g,k,fun x => ?_⟩
  rw [←hv,←map_nsmul]
  change v ((2:ℕ) • x,T x)=v ((2:ℕ) • x,0)+v (0,T x)
  rw [←map_add,Prod.mk_add_mk,zero_add,add_zero]

theorem relation [Fintype J] (h : Sees T l) (h2 : ∀ x : M, (2:ℕ)^a • x=0)
    (ht : T^b=0) (f : Char M) (hf : ∀ x, (2:ℕ) • x=0 → T x=0 → f x=0) :
    ∃ g k : J × Fin b → ℕ,
      ∀ x, f x=(2:ℕ) • read T l b g x + read T l b k (T x) := by
  obtain ⟨g,k,hg⟩ := split T f hf
  obtain ⟨g',hg'⟩ := span T l h h2 ht g
  obtain ⟨k',hk'⟩ := span T l h h2 ht k
  exact ⟨g',k',by intro x;rw [hg,hg',hk']⟩

end DotsCT.Dual
#print axioms DotsCT.Dual.descend
#print axioms DotsCT.Dual.expand
#print axioms DotsCT.Dual.probes_injective
#print axioms DotsCT.Dual.span
#print axioms DotsCT.Dual.relation