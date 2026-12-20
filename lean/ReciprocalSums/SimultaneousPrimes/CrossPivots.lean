import ReciprocalSums.SimultaneousPrimes.CrossBlocks
import Mathlib.Tactic.FieldSimp

/-!
Three-pivot elimination for a paired multiplicative Kummer model.
The local input is isolated in BlockLaws: support, individual residue
tests, and closure under the three specified *pairs*.  It does not include
a global dimension bound or a global representative theorem.
-/

namespace ReciprocalSums.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000

def FirstSupport (l₁ l₂ r s t w q : ℕ) (x : ℚ) : Prop :=
  ∃ (i j k f g h m : ℕ) (z : ℚ), x =
    z^2 * r^i * s^j * t^k * l₁^f * l₂^g * w^h * q^m

/-- The three first projections modulo squares, in elimination order. -/
structure PivotShape (l₁ l₂ r s t w q : ℕ) (α β p : ℚ) : Prop where
  ha : ∃ v : ℚ, α = v^2 * r * s * t * l₁ * l₂ * w
  hb : ∃ v : ℚ, β = v^2 * s * t * q
  hc : ∃ v : ℚ, p = v^2 * r * s

def columns (a b c : ℚ) (i j k : ℕ) : ℚ := a^i*b^j*c^k
abbrev ThreeBits := Fin 2 × Fin 2 × Fin 2
def narrow (i j k : ℕ) : ThreeBits :=
  (⟨i%2, by omega⟩,⟨j%2, by omega⟩,⟨k%2, by omega⟩)
def keyValue (a b c : ℚ) (v : ThreeBits) : ℚ :=
  columns a b c v.1.val v.2.1.val v.2.2.val

def Moves (F : ℚ → ℚ → Prop) (a b : ℚ) : Prop :=
  ∀ x y, F x y → F (x*a) (y*b)

structure BlockLaws (F : ℚ → ℚ → Prop) (l₁ l₂ r s u n t w q : ℕ)
    (α β p Y : ℚ) : Prop where
  translateA : Moves F α (α*(α-β))
  translateB : Moves F β (-(α-β))
  translateP : Moves F p Y
  support : ∀ x y, F x y → FirstSupport l₁ l₂ r s t w q x
  dyad : ∀ x y, F x y → ∀ (i j k m : ℕ) (z : ℚ),
    x = z^2*(firstWord l₁ l₂ s t i j k m:ℚ) →
    firstWord l₁ l₂ s t i j k m % 8 = 1
  at_un : ∀ x y, F x y → ∀ (i j k m : ℕ) (z : ℚ),
    x = z^2*(firstWord l₁ l₂ s t i j k m:ℚ) →
    J(firstWord l₁ l₂ s t i j k m | u) = 1 ∧
    J(firstWord l₁ l₂ s t i j k m | n) = 1
  other : ∀ x y, F x y → IsSquare x → SecondRows l₁ l₂ r u n t y

variable {l₁ l₂ r s u n t w q : ℕ} {α β p Y x y : ℚ} {F : ℚ → ℚ → Prop}

theorem Moves.pow {a b : ℚ} (h : Moves F a b) (m : ℕ) : Moves F (a^m) (b^m) := by
  intro x y hx
  induction m with
  | zero => simpa only [pow_zero,mul_one] using hx
  | succ m ih => simpa only [pow_succ,mul_assoc] using h _ _ ih

theorem BlockLaws.by_columns (h : BlockLaws F l₁ l₂ r s u n t w q α β p Y)
    (i j k : ℕ) : Moves F (columns α β p i j k)
        (columns (α*(α-β)) (-(α-β)) Y i j k) := by
  intro x y hx
  have hm := h.translateP.pow k _ _ (h.translateB.pow j _ _ (h.translateA.pow i x y hx))
  simpa only [columns,mul_assoc] using hm

/-- Only the pivot exponents h,m and i+h enter the compensating translates.
    The other prime exponents are arbitrary. -/
theorem PivotShape.collect (sh : PivotShape l₁ l₂ r s t w q α β p)
    (hx : FirstSupport l₁ l₂ r s t w q x) :
    ∃ (u₀ u₁ u₂ i j k m : ℕ) (z : ℚ),
      x * columns α β p u₀ u₁ u₂ = z^2*(firstWord l₁ l₂ s t i j k m:ℚ) := by
  obtain ⟨i,j,k,f,g,h,m,z,hx⟩ := hx
  obtain ⟨a,ha⟩ := sh.ha
  obtain ⟨b,hb⟩ := sh.hb
  obtain ⟨c,hc⟩ := sh.hc
  refine ⟨h,m,i+h,f+h,g+h,j+m+i+h+h,k+h+m,
    z*a^h*b^m*(c*r)^(i+h)*w^h*q^m,?_⟩
  rw [hx,columns,ha,hb,hc,firstWord]
  push_cast
  simp only [mul_pow,pow_add,← pow_mul]
  ring

theorem columns_ne {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (i j k : ℕ) : columns a b c i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero i ha) (pow_ne_zero j hb)) (pow_ne_zero k hc)

theorem trim_columns {a b c z : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {i j k : ℕ} (h : IsSquare (z*columns a b c i j k)) :
    IsSquare (z/keyValue a b c (narrow i j k)) := by
  have hne := columns_ne ha hb hc i j k
  have hsq : IsSquare (columns a b c i j k * keyValue a b c (narrow i j k)) := by
    have he (m : ℕ) : Even (m + m%2) := ⟨m/2 + m%2,by omega⟩
    change IsSquare (a^i*b^j*c^k*(a^(i%2)*b^(j%2)*c^(k%2)))
    rw [show a^i*b^j*c^k*(a^(i%2)*b^(j%2)*c^(k%2)) =
      a^(i+i%2)*b^(j+j%2)*c^(k+k%2) by simp only [pow_add]; ring]
    exact (((he i).isSquare_pow a).mul ((he j).isSquare_pow b)).mul ((he k).isSquare_pow c)
  have hne' : keyValue a b c (narrow i j k) ≠ 0 := columns_ne ha hb hc _ _ _
  rw [show z/keyValue a b c (narrow i j k) = z*columns a b c i j k /
    (columns a b c i j k * keyValue a b c (narrow i j k)) by field_simp]
  exact h.div hsq

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

/-- One index for both projections. In particular the second coordinate
    is not chosen afresh after the first projection has been reduced. -/
theorem three_pivots (sh : PivotShape l₁ l₂ r s t w q α β p)
    (laws : BlockLaws F l₁ l₂ r s u n t w q α β p Y)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) (hpos : p ≠ 0) (hY : Y ≠ 0)
    (hxy : F x y) :
    ∃ v : ThreeBits, IsSquare (x/keyValue α β p v) ∧
      IsSquare (y/keyValue (α*(α-β)) (-(α-β)) Y v) := by
  obtain ⟨i,j,k,f,g,h,m,z,hz⟩ := sh.collect (laws.support x y hxy)
  have hm := laws.by_columns i j k x y hxy
  have h8 := laws.dyad _ _ hm f g h m z hz
  have hun := laws.at_un _ _ hm f g h m z hz
  have hrow : FirstRows l₁ l₂ s u n t (x * columns α β p i j k) :=
    ⟨f,g,h,m,z,hz,h8,hun⟩
  obtain ⟨hx,hy⟩ := d.blocks_separate hp hrow (laws.other _ _ hm)
  exact ⟨narrow i j k, trim_columns ha hb hpos hx,
    trim_columns (mul_ne_zero ha (sub_ne_zero.mpr hab)) (neg_ne_zero.mpr (sub_ne_zero.mpr hab))
      hY hy⟩

end MovingData
end ReciprocalSums.CrossPrime
