import DotsCrossPivots
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! Independence of the three first projections and the exact size of
    the ordinary square-class quotient, given the explicitly listed
    local laws. The order of the detecting primes is w, q, r. -/

namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- A signed integer lift of the parity of a valuation. -/
def TraceParity (j : ℕ) (x : ℚ) (i : ℤ) : Prop :=
  ∃ z : ℤ, padicValRat j x = 2*z+i

theorem TraceParity.compare {j : ℕ} [Fact j.Prime] {x y : ℚ} {k m : ℤ}
    (hx : TraceParity j x k) (hy : TraceParity j y m)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : IsSquare (x/y)) :
    ∃ v : ℤ, k-m = 2*v := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨z,hz⟩ := h
  have he : padicValRat j (x/y) = padicValRat j (z^2) := by rw [hz,sq]
  rw [padicValRat.div hx0 hy0,padicValRat.pow,hu,hv,Nat.cast_two] at he
  exact ⟨padicValRat j z - u + v,by omega⟩

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable {α β p Y : ℚ} {F : ℚ → ℚ → Prop}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem offValue (i j : Fin 9) (h : i ≠ j) :
    padicValRat ([l₁,l₂,r,s,u,n,t,w,q].get i)
      ([l₁,l₂,r,s,u,n,t,w,q].get j : ℕ) = 0 := by
  let L := [l₁,l₂,r,s,u,n,t,w,q]
  have hi := d.primes _ (List.get_mem L i)
  have hj := d.primes _ (List.get_mem L j)
  have hn : L.get i ≠ L.get j := fun hij => h (d.distinct.injective_get hij)
  change padicValRat (L.get i) (L.get j) = 0
  rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd
    (hi.coprime_iff_not_dvd.mp ((Nat.coprime_primes hi hj).mpr hn)),Nat.cast_zero]

theorem column_trace (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0)
    (j : ℕ) [Fact j.Prime] (v : ThreeBits) :
    TraceParity j (keyValue α β p v)
      ((v.1.val:ℤ)*(padicValRat j r+padicValRat j s+padicValRat j t+
        padicValRat j l₁+padicValRat j l₂+padicValRat j w) +
       (v.2.1.val:ℤ)*(padicValRat j s+padicValRat j t+padicValRat j q) +
       (v.2.2.val:ℤ)*(padicValRat j r+padicValRat j s)) := by
  obtain ⟨x,hx⟩ := sh.ha
  obtain ⟨y,hy⟩ := sh.hb
  obtain ⟨z,hz⟩ := sh.hc
  have nx : x ≠ 0 := by intro e; simp [e] at hx; exact ha hx
  have ny : y ≠ 0 := by intro e; simp [e] at hy; exact hb hy
  have nz : z ≠ 0 := by intro e; simp [e] at hz; exact hc hz
  have h₁ := (d.primes l₁ (by simp)).pos
  have h₂ := (d.primes l₂ (by simp)).pos
  have hr := (d.primes r (by simp)).pos
  have hs := (d.primes s (by simp)).pos
  have ht := (d.primes t (by simp)).pos
  have hw := (d.primes w (by simp)).pos
  have hq := (d.primes q (by simp)).pos
  refine ⟨v.1.val*padicValRat j x + v.2.1.val*padicValRat j y + v.2.2.val*padicValRat j z,?_⟩
  unfold keyValue columns
  rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hc),
    padicValRat.mul (pow_ne_zero _ ha) (pow_ne_zero _ hb),padicValRat.pow,padicValRat.pow,
    padicValRat.pow,hx,hy,hz]
  simp (disch := positivity) only [padicValRat.mul,padicValRat.pow,Nat.cast_two]
  ring

theorem column_w (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0) (v : ThreeBits) :
    TraceParity w (keyValue α β p v) (v.1.val:ℤ) := by
  have hj := d.primes w (by simp)
  have : Fact w.Prime := ⟨hj⟩
  have tr := d.column_trace sh ha hb hc w v
  have h0 : padicValRat w l₁ = 0 := d.offValue 7 0 (by decide)
  have h1 : padicValRat w l₂ = 0 := d.offValue 7 1 (by decide)
  have h2 : padicValRat w r = 0 := d.offValue 7 2 (by decide)
  have h3 : padicValRat w s = 0 := d.offValue 7 3 (by decide)
  have h6 : padicValRat w t = 0 := d.offValue 7 6 (by decide)
  have h8 : padicValRat w q = 0 := d.offValue 7 8 (by decide)
  simpa only [padicValRat.self hj.one_lt,h0,h1,h2,h3,h6,h8,
    add_zero,zero_add,mul_zero,mul_one] using tr

theorem column_q (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0) (v : ThreeBits) :
    TraceParity q (keyValue α β p v) (v.2.1.val:ℤ) := by
  have hj := d.primes q (by simp)
  have : Fact q.Prime := ⟨hj⟩
  have tr := d.column_trace sh ha hb hc q v
  have h0 : padicValRat q l₁ = 0 := d.offValue 8 0 (by decide)
  have h1 : padicValRat q l₂ = 0 := d.offValue 8 1 (by decide)
  have h2 : padicValRat q r = 0 := d.offValue 8 2 (by decide)
  have h3 : padicValRat q s = 0 := d.offValue 8 3 (by decide)
  have h6 : padicValRat q t = 0 := d.offValue 8 6 (by decide)
  have h7 : padicValRat q w = 0 := d.offValue 8 7 (by decide)
  simpa only [padicValRat.self hj.one_lt,h0,h1,h2,h3,h6,h7,
    add_zero,zero_add,mul_zero,mul_one] using tr

theorem column_r (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0) (v : ThreeBits) :
    TraceParity r (keyValue α β p v) ((v.1.val:ℤ)+v.2.2.val) := by
  have hj := d.primes r (by simp)
  have : Fact r.Prime := ⟨hj⟩
  have tr := d.column_trace sh ha hb hc r v
  have h0 : padicValRat r l₁ = 0 := d.offValue 2 0 (by decide)
  have h1 : padicValRat r l₂ = 0 := d.offValue 2 1 (by decide)
  have h3 : padicValRat r s = 0 := d.offValue 2 3 (by decide)
  have h6 : padicValRat r t = 0 := d.offValue 2 6 (by decide)
  have h7 : padicValRat r w = 0 := d.offValue 2 7 (by decide)
  have h8 : padicValRat r q = 0 := d.offValue 2 8 (by decide)
  simpa only [padicValRat.self hj.one_lt,h0,h1,h3,h6,h7,h8,
    add_zero,zero_add,mul_zero,mul_one] using tr

theorem keys_independent (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0) {i j : ThreeBits}
    (h : IsSquare (keyValue α β p i / keyValue α β p j)) : i = j := by
  have : Fact w.Prime := ⟨d.primes w (by simp)⟩
  have : Fact q.Prime := ⟨d.primes q (by simp)⟩
  have : Fact r.Prime := ⟨d.primes r (by simp)⟩
  have ne (v : ThreeBits) : keyValue α β p v ≠ 0 := columns_ne ha hb hc _ _ _
  obtain ⟨u₁,h₁⟩ := (d.column_w sh ha hb hc i).compare (d.column_w sh ha hb hc j) (ne i) (ne j) h
  obtain ⟨u₂,h₂⟩ := (d.column_q sh ha hb hc i).compare (d.column_q sh ha hb hc j) (ne i) (ne j) h
  obtain ⟨u₃,h₃⟩ := (d.column_r sh ha hb hc i).compare (d.column_r sh ha hb hc j) (ne i) (ne j) h
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega

theorem off_roots (sh : PivotShape l₁ l₂ r s t w q α β p)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : p ≠ 0) :
    ¬IsSquare (1/p) ∧ ¬IsSquare ((α*β)/p) ∧ ¬IsSquare (α/p) ∧ ¬IsSquare (β/p) := by
  have bad (i : ThreeBits) (hi : i ≠ (0,0,1)) :
      ¬IsSquare (keyValue α β p i / keyValue α β p (0,0,1)) :=
    fun h => hi (d.keys_independent sh ha hb hc h)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [keyValue,columns] using bad (0,0,0) (by decide)
  · simpa [keyValue,columns] using bad (1,1,0) (by decide)
  · simpa [keyValue,columns] using bad (1,0,0) (by decide)
  · simpa [keyValue,columns] using bad (0,1,0) (by decide)

include hp

/-- Transport to any model whose representatives are precisely the paired
    square classes. No cardinality or finite generation premise is used. -/
theorem eight_classes (sh : PivotShape l₁ l₂ r s t w q α β p)
    (laws : BlockLaws F l₁ l₂ r s u n t w q α β p Y)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) (hc : p ≠ 0) (hY : Y ≠ 0)
    (h₀ : F 1 1)
    {Z : Type*} (π : ∀ x y, F x y → Z)
    (hsur : ∀ z, ∃ (x y : ℚ) (h : F x y), π x y h = z)
    (hker : ∀ x y x' y' (h : F x y) (h' : F x' y'),
      π x y h = π x' y' h' ↔ IsSquare (x/x') ∧ IsSquare (y/y')) :
    Nat.card Z = 8 := by
  let X := keyValue α β p
  let R := keyValue (α*(α-β)) (-(α-β)) Y
  have tag (v : ThreeBits) : F (X v) (R v) := by
    have h := laws.by_columns v.1.val v.2.1.val v.2.2.val 1 1 h₀
    rw [one_mul,one_mul] at h
    exact h
  let f := fun v : ThreeBits => π (X v) (R v) (tag v)
  have hi : Function.Injective f := by
    intro i j hij
    exact d.keys_independent sh ha hb hc (i:=i) (j:=j) ((hker _ _ _ _ (tag i) (tag j)).mp hij).1
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,y,h,rfl⟩ := hsur z
    obtain ⟨v,hv⟩ := d.three_pivots hp sh laws ha hb hab hc hY h
    exact ⟨v, ((hker _ _ _ _ h (tag v)).mpr hv).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  norm_num [ThreeBits,Nat.card_eq_fintype_card]

#print axioms keys_independent
#print axioms off_roots
#print axioms eight_classes
end MovingData
end DotsLift.CrossPrime
