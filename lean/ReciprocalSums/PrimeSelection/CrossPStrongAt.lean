import ReciprocalSums.PrimeSelection.CrossPStrong

/-! The two required odd unshared places remain usable after adjoining
the square root of two. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Selmer ReciprocalSums.CrossX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace Govern
private theorem odd_aux {j : ℕ} [Fact j.Prime] {x : ℚ}
    (hx : TraceParity j x 1) : ¬IsSquare x := by
  obtain ⟨u,hu⟩ := hx
  rintro ⟨z,hz⟩
  rw [hz,←pow_two,padicValRat.pow,Nat.cast_two] at hu
  omega

private theorem join_aux {j : ℕ} [Fact j.Prime] {x y : ℚ} {i k : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (tx : TraceParity j x i) (ty : TraceParity j y k) :
    TraceParity j (x*y) (i+k) := by
  obtain ⟨u,hu⟩ := tx
  obtain ⟨v,hv⟩ := ty
  exact ⟨u+v,by rw [padicValRat.mul hx hy,hu,hv];ring⟩

private theorem separate_aux {j : ℕ} [Fact j.Prime] {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (tx : TraceParity j a 0) (ty : TraceParity j b 1) (tz : TraceParity j c 0) :
    Triad.SeparateRad a b c := by
  have tb : TraceParity j (b*c) 1 := by simpa using join_aux hb hc ty tz
  have tab : TraceParity j (a*b) 1 := by simpa using join_aux ha hb tx ty
  have tall : TraceParity j (a*(b*c)) 1 := by simpa using join_aux ha (mul_ne_zero hb hc) tx tb
  exact ⟨odd_aux ty,odd_aux tab,odd_aux tb,odd_aux tall⟩


private theorem even_two {p:ℕ} [Fact p.Prime] (h:p≠2) : TraceParity p 2 0 := by
  have he : padicValRat p ((2:ℕ):ℚ)=0 := by
    have hp := (inferInstance : Fact p.Prime).out
    rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp Nat.prime_two).mpr h)), Nat.cast_zero]
  refine ⟨0,?_⟩
  norm_num at he ⊢
  exact he

end Govern
namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem strong_cross {ξ η ζ δ:Quad ℚ}
    (hξ:Cuts (alpha ((A:ℚ)/D) a b r s) ξ)
    (hη:Cuts (alpha ((A:ℚ)/D) a b r s *
      (alpha ((A:ℚ)/D) a b r s - beta ((A:ℚ)/D) a b r s)) η)
    (hζ:Cuts (beta ((A:ℚ)/D) a b r s * ((r:ℚ)/s)) ζ) :
    Govern.StrongCross (ξ,η) (ζ,δ) := by
  let x := alpha ((A:ℚ)/D) a b r s
  let y := beta ((A:ℚ)/D) a b r s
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
  have pn := d.primes n (by simp)
  have : Fact n.Prime := ⟨pn⟩
  have hn₀ : padicValRat n l₁=0 := d.offValue 5 0 (by decide)
  have hn₁ : padicValRat n l₂=0 := d.offValue 5 1 (by decide)
  have hn₂ : padicValRat n r=0 := d.offValue 5 2 (by decide)
  have hn₃ : padicValRat n s=0 := d.offValue 5 3 (by decide)
  have hn₄ : padicValRat n u=0 := d.offValue 5 4 (by decide)
  have hn₆ : padicValRat n t=0 := d.offValue 5 6 (by decide)
  have hn₇ : padicValRat n w=0 := d.offValue 5 7 (by decide)
  have hn₈ : padicValRat n q=0 := d.offValue 5 8 (by decide)
  have hna : TraceParity n x 0 := by
    simpa [keyValue,columns,hn₀,hn₁,hn₂,hn₃,hn₆,hn₇,hn₈] using
      d.column_trace sh ha.ne' hb.ne' hc.ne' n (1,0,0)
  have hng : TraceParity n (x-y) 1 := by
    refine ⟨padicValRat n z,?_⟩
    change padicValRat n (alpha ((A:ℚ)/D) a b r s-beta ((A:ℚ)/D) a b r s)=_
    rw [hg]
    simp (disch := positivity) only [padicValRat.mul,padicValRat.pow,Nat.cast_two,
      hn₃,hn₄,hn₆,padicValRat.self pn.one_lt,add_zero]
  have hq2 := Govern.even_two (p:=q) (by have := d.q8;omega)
  have hn2 := Govern.even_two (p:=n) (by have := d.n8;omega)
  have ng := (sub_pos.mpr hlt).ne'
  have ny := mul_ne_zero hb.ne' hc.ne'
  have nn := mul_ne_zero ha.ne' ng
  refine Govern.strong_of_pivots (d.radical_frame hp) (d.cross_radical hp) ?_ ?_ hξ hη hζ
  · exact Govern.separate_aux ha.ne' (mul_ne_zero ny two_ne_zero) nn hqa
      (by simpa using Govern.join_aux ny two_ne_zero hqb hq2)
      (by simpa using Govern.join_aux ha.ne' ng hqa hqg)
  exact Govern.separate_aux ha.ne' nn two_ne_zero hna
    (by simpa using Govern.join_aux ha.ne' ng hna hng) hn2

end MovingData
end ReciprocalSums.CrossPrime
