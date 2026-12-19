import ReciprocalSums.CMForms.CMCycle
import ReciprocalSums.KummerTheory.New
import ReciprocalSums.KummerTheory.Fixed

/-! A simultaneous inert-prime calculation on every new kernel,
on the raw marked coordinates before projecting to a modular quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TameLine
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {m t v : AA} {u y : k}

theorem large_kernel (hm : Sp ρ m u) (ht : Sp ρ t y) (hv : v≠0) (h : Sp ρ v⁻¹ 0) :
    Sp ρ (factor m t v) (-y) := by
  have a : Sp ρ (t-m*v⁻¹) y := by simpa only [mul_zero,sub_zero] using spSub ht (hm.mul h)
  have b : Sp ρ (t*v⁻¹-1) (-1) := by simpa only [mul_zero,zero_sub] using spSub (ht.mul h) (Sp.one ρ)
  rw [factor,←mul_div_mul_right _ _ (inv_ne_zero hv),sub_mul,sub_mul,
    mul_assoc t v,mul_inv_cancel₀ hv,mul_one]
  simpa only [div_neg,div_one] using spDiv a b (neg_ne_zero.mpr one_ne_zero)

theorem constant_product {J : Type*} (s : Finset J) (f : J → AA)
    (h : ∀ j ∈ s, Sp ρ (f j) y) :
    Sp ρ (∏ j ∈ s, f j) (y^s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa only [card_empty,pow_zero,prod_empty] using Sp.one ρ
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable {q : ℕ} [Fact q.Prime] {V : ZMod q → AA}

theorem frobenius (hm : Sp ρ m u) (ht : Sp ρ t y)
    (hv : ∀ i : ZMod q, i≠0 → V i≠0 ∧ Sp ρ (V i)⁻¹ 0) :
    Sp ρ (push m t V) (y^q) := by
  have h₁ {r : AA} {s : k} (h : Sp ρ r s) :
      Sp ρ (old m r V) (s*(-s)^(q-1)) := by
    letI : DecidableEq (ZMod q) := fun i j => Classical.propDecidable (i=j)
    have he := constant_product (univ.erase (0:ZMod q)) (fun j => factor m r (V j))
      (fun j hj => large_kernel hm h (hv j (mem_erase.mp hj).1).1 (hv j (mem_erase.mp hj).1).2)
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at he
    exact h.mul he
  have hden := h₁ (Sp.one ρ)
  rw [one_mul] at hden
  have he := spDiv (h₁ ht) hden (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [show -y=(-1)*y by ring,mul_pow,mul_left_comm y,mul_div_cancel_left₀ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),←pow_succ',Nat.sub_add_cancel
      (Fact.out : q.Prime).pos] at he
  exact he

end ReciprocalSums.ComplexMultiplication.Norm

namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TameLine
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.Diophantine.Division
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ} {χ : Quad ℚ}
  [Fact q.Prime] [CharP k q] [IsAlgClosed k] {σ : inertiaOver χ ρ}
variable {L : PeriodPair} {a b : ℂ} {ι : AA →+* ℂ} (A : Frame ι L a b)

def axis (l : Option (ZMod q)) : ZMod q →+ Points A.μ :=
  (A.entry q).comp (ray q l)

theorem axis_injective (l : Option (ZMod q)) : Function.Injective (A.axis l) := by
  refine (A.independent q).comp ?_
  intro x y he
  cases l with
  | none => exact congrArg Prod.fst he
  | some d => exact congrArg Prod.snd he

theorem axis_nonzero (l : Option (ZMod q)) {i : ZMod q} (hi : i≠0) : A.axis l i≠0 :=
  fun h => hi (A.axis_injective l (h.trans (map_zero _).symm))

def child (l : Option (ZMod q)) (t : AA) :=
  push A.μ t (fun i => xc (A.axis l i))

theorem coordinates (hq : 2<q) (hσ : Universal q (q+1) σ)
    (hb : RealSlope.OldAt ρ q A.μ) {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    (∀ (l : Option (ZMod q)) (t : AA) (y : k), Sp ρ t y → Sp ρ (A.child l t) (y^q)) ∧
    ∀ l : Option (ZMod q), ∃ e : Fin (q+1) ≃ Option (ZMod q),
      (∀ (i : Fin (q+1)) (t : AA), (σ^i.val).val.val (A.child l t) =
        A.child (e i) ((σ^i.val).val.val t)) ∧
      ∀ t : AA, (σ^(q+1)).val.val (A.child l t) =
        A.child l ((σ^(q+1)).val.val t) := by
  constructor
  · intro l t y hy
    obtain ⟨m,_,hm⟩ := hb.1.1
    apply ReciprocalSums.ComplexMultiplication.Norm.frobenius hm hy
    exact fun i h => A.q_inverse hq hb.1 he hw hwL hi hn (A.axis l i)
      (A.axis_nonzero _ h) (A.torsion _)
  · intro l
    have hm (g : inertiaOver χ ρ) : g.val.val A.μ=A.μ :=
      (hb.2 g.val.val g.property).choose
    obtain ⟨⟨e,hy⟩,⟨v,hv⟩⟩ := A.cycles hq hσ hm hb.1 he hw hwL hi hn
      (A.axis l 1) (A.axis_nonzero _ one_ne_zero) (A.torsion _)
    refine ⟨e,?_,?_⟩
    · intro i t
      obtain ⟨u,hu⟩ := hy i
      exact galois_line (hm (σ^i.val)) (A.axis l) (A.axis (e i)) u hu t
    · intro t
      exact galois_nsmul (hm (σ^(q+1))) (A.axis l) (A.axis l) v hv t

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
