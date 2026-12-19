import ReciprocalSums.PrimeSelection.CrossPGovern
import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.Arithmetic.Quartic

/-! A single q-valuation tests the extra radical C₁; the other
required independent flip is already available at n. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols ReciprocalSums.CrossX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Govern
private theorem separate_flip {a b c : ℚ} {x y z : Ω ℚ}
    (h : Triad.SeparateRad a b c) (hc : 0 < c)
    (hx : x^2 = ι ℚ a) (hy : y^2 = ι ℚ b) (hz : z^2 = ι ℚ c) :
    ∃ σ : Γ ℚ, σ x = x ∧ σ y = -y ∧ σ z = z := by
  obtain ⟨τ,ht,hts⟩ := independent_flip h.1 h.2.1 hx hy
  rcases quadratic_sign hz τ with hti|hti
  · exact ⟨τ,ht,hts,hti⟩
  have hp : (y*z)^2 = ι ℚ (b*c) := by rw [mul_pow,hy,hz,map_mul]
  obtain ⟨σ,hσ,hs⟩ := independent_flip h.2.2.1 h.2.2.2 hx hp
  have nz : z ≠ 0 := by
    intro he
    rw [he] at hz
    exact emb_zero hc.ne' (by simpa using hz.symm)
  rw [map_mul] at hs
  rcases quadratic_sign hz σ with hi|hi
  · rw [hi,←neg_mul] at hs
    exact ⟨σ,hσ,mul_right_cancel₀ nz hs,hi⟩
  rw [hi,mul_neg,neg_inj] at hs
  have hs' := mul_right_cancel₀ nz hs
  exact ⟨τ*σ, by rw [AlgEquiv.mul_apply,hσ,ht],
    by rw [AlgEquiv.mul_apply,hs',hts],
    by rw [AlgEquiv.mul_apply,hi,map_neg,hti,neg_neg]⟩

private theorem bits_fixed {ξ : Quad ℚ} {z : Ω ℚ} {σ : Γ ℚ}
    (hz : z≠0) (ax : ∀ τ : Γ ℚ, τ z=ReciprocalSums.Selmer.sign (Ω ℚ) (ξ τ)*z) (h : σ z=z) :
    bits ξ σ=0 := by
  have hs : ξ σ=1 := by
    apply sign_inj (Ω ℚ)
    rw [sign_one]
    exact mul_right_cancel₀ hz ((ax σ).symm.trans (h.trans (one_mul z).symm))
  simp [bits,hs]

private theorem bits_negated {ξ : Quad ℚ} {z : Ω ℚ} {σ : Γ ℚ}
    (hz : z≠0) (ax : ∀ τ : Γ ℚ, τ z=ReciprocalSums.Selmer.sign (Ω ℚ) (ξ τ)*z) (h : σ z= -z) :
    bits ξ σ=1 := by
  have hs : ξ σ= -1 := by
    apply sign_inj (Ω ℚ)
    rw [sign_neg_one]
    exact mul_right_cancel₀ hz ((ax σ).symm.trans (h.trans (neg_one_mul z).symm))
  simp [bits,hs]

theorem crossed_of_pivot {α β p : ℚ} {ξ η ζ δ : Quad ℚ}
    (ha : Triad.RadicalFrame α β)
    (hs : Triad.SeparateRad α (β*p) (α*(α-β)))
    (hξ : Cuts α ξ) (hη : Cuts (α*(α-β)) η) (hζ : Cuts (β*p) ζ) :
    Crossed (ξ,η) (ζ,δ) := by
  obtain ⟨x,hx,sx,ax⟩ := hξ
  obtain ⟨y,hy,sy,ay⟩ := hη
  obtain ⟨z,hz,sz,az⟩ := hζ
  obtain ⟨g,gu,gv,gw⟩ := separate_flip hs
    (mul_pos (ha.pos.trans ha.lt) (sub_pos.mpr ha.lt)) sx sz sy
  obtain ⟨j,ju,jv⟩ := independent_flip ha.right.1 ha.right.2.1 sx sy
  exact ⟨g,j,Prod.ext (bits_fixed hx ax gu) (bits_fixed hy ay gw),bits_negated hz az gv,
    Prod.ext (bits_fixed hx ax ju) (bits_negated hy ay jv)⟩

private theorem odd_class {j : ℕ} [Fact j.Prime] {x : ℚ}
    (hx : TraceParity j x 1) : ¬IsSquare x := by
  obtain ⟨u,hu⟩ := hx
  rintro ⟨z,hz⟩
  rw [hz,←pow_two,padicValRat.pow,Nat.cast_two] at hu
  omega

private theorem join_class {j : ℕ} [Fact j.Prime] {x y : ℚ} {i k : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (tx : TraceParity j x i) (ty : TraceParity j y k) :
    TraceParity j (x*y) (i+k) := by
  obtain ⟨u,hu⟩ := tx
  obtain ⟨v,hv⟩ := ty
  exact ⟨u+v,by rw [padicValRat.mul hx hy,hu,hv];ring⟩

private theorem separate_of_parity {j : ℕ} [Fact j.Prime] {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (tx : TraceParity j a 0) (ty : TraceParity j b 1) (tz : TraceParity j c 0) :
    Triad.SeparateRad a b c := by
  have tb : TraceParity j (b*c) 1 := by simpa using join_class hb hc ty tz
  have tab : TraceParity j (a*b) 1 := by simpa using join_class ha hb tx ty
  have tall : TraceParity j (a*(b*c)) 1 := by simpa using join_class ha (mul_ne_zero hb hc) tx tb
  exact ⟨odd_class ty,odd_class tab,odd_class tb,odd_class tall⟩

end Govern
namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem cross_radical :
    let x := alpha ((A:ℚ)/D) a b r s
    let y := beta ((A:ℚ)/D) a b r s
    Triad.SeparateRad x (y*((r:ℚ)/s)) (x*(x-y)) := by
  intro x y
  obtain ⟨hb,hlt,hap,_⟩ := d.real_order hp
  have ha := hb.trans hlt
  have hc := ha.trans hap
  have sh := d.real_shape hp
  have : Fact q.Prime := ⟨d.primes q (by simp)⟩
  have hqa : TraceParity q x 0 := by
    simpa [keyValue,columns] using d.column_q sh ha.ne' hb.ne' hc.ne' (1,0,0)
  have hqb : TraceParity q (y*((r:ℚ)/s)) 1 := by
    simpa [keyValue,columns] using d.column_q sh ha.ne' hb.ne' hc.ne' (0,1,1)
  have hq₃ : padicValRat q s=0 := d.offValue 8 3 (by decide)
  have hq₄ : padicValRat q u=0 := d.offValue 8 4 (by decide)
  have hq₅ : padicValRat q n=0 := d.offValue 8 5 (by decide)
  have hq₆ : padicValRat q t=0 := d.offValue 8 6 (by decide)
  obtain ⟨z,hz,hg⟩ := d.gap_square_factor hp
  have hs := (d.primes s (by simp)).pos
  have hu := (d.primes u (by simp)).pos
  have ht := (d.primes t (by simp)).pos
  have hn := (d.primes n (by simp)).pos
  have hqg : TraceParity q (x-y) 0 := by
    refine ⟨padicValRat q z,?_⟩
    change padicValRat q (alpha ((A:ℚ)/D) a b r s-beta ((A:ℚ)/D) a b r s)=_
    rw [hg]
    simp (disch := positivity) only [padicValRat.mul,padicValRat.pow,Nat.cast_two,
      hq₃,hq₄,hq₅,hq₆,add_zero]
  have ng := (sub_pos.mpr hlt).ne'
  exact Govern.separate_of_parity ha.ne' (mul_ne_zero hb.ne' hc.ne') (mul_ne_zero ha.ne' ng)
    hqa hqb (by simpa using Govern.join_class ha.ne' ng hqa hqg)

end MovingData
end ReciprocalSums.CrossPrime
