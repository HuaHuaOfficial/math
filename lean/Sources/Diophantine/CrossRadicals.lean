import DotsCrossRoot

/-! The 4-division field must be calculated for the original cubic,
not for its quadratic twist to the Legendre curve.  The three positive
radicands are α, αβ, α(α−β); the fourth one is −α. -/
namespace DotsLift.CrossPrime
open DotsLift.CrossX
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace Triad

/-- Fix √a and √c while changing the sign of √b. -/
def SeparateRad (a b c : ℚ) : Prop :=
  ¬IsSquare b ∧ ¬IsSquare (a*b) ∧ ¬IsSquare (b*c) ∧ ¬IsSquare (a*(b*c))

structure RadicalFrame (α β : ℚ) : Prop where
  pos : 0 < β
  lt : β < α
  first : SeparateRad (α*β) α (α*(α-β))
  left : SeparateRad α (α*β) (α*(α-β))
  right : SeparateRad α (α*(α-β)) (α*β)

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
    SeparateRad a b c := by
  have tb : TraceParity j (b*c) 1 := by simpa using join_class hb hc ty tz
  have tab : TraceParity j (a*b) 1 := by simpa using join_class ha hb tx ty
  have tall : TraceParity j (a*(b*c)) 1 := by simpa using join_class ha (mul_ne_zero hb hc) tx tb
  exact ⟨odd_class ty,odd_class tab,odd_class tb,odd_class tall⟩

theorem radical_frame_of_parities {w q n : ℕ} [Fact w.Prime] [Fact q.Prime] [Fact n.Prime]
    {α β : ℚ} (hb : 0 < β) (hlt : β < α)
    (hw : TraceParity w α 1)
    (hqa : TraceParity q α 0) (hqb : TraceParity q β 1) (hqg : TraceParity q (α-β) 0)
    (hna : TraceParity n α 0) (hnb : TraceParity n β 0) (hng : TraceParity n (α-β) 1) :
    RadicalFrame α β := by
  have na := (hb.trans hlt).ne'
  have ng := (sub_pos.mpr hlt).ne'
  have leg := mul_ne_zero na hb.ne'
  have lat := mul_ne_zero na ng
  have hl : SeparateRad α (α*β) (α*(α-β)) :=
    separate_of_parity na leg lat hqa
      (by simpa using join_class na hb.ne' hqa hqb)
      (by simpa using join_class na ng hqa hqg)
  have hr : SeparateRad α (α*(α-β)) (α*β) :=
    separate_of_parity na lat leg hna
      (by simpa using join_class na ng hna hng)
      (by simpa using join_class na hb.ne' hna hnb)
  refine ⟨hb,hlt,⟨odd_class hw,?_,hr.2.1,?_⟩,hl,hr⟩
  · rw [mul_comm];exact hl.2.1
  · rw [mul_left_comm];exact hl.2.2.2
end Triad

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem gap_square_factor :
    ∃ x : ℚ, x ≠ 0 ∧
      alpha ((A:ℚ)/D) a b r s - beta ((A:ℚ)/D) a b r s =
        x^2*(s:ℚ)*t*u*n := by
  have hv := values hp.Dpos d
  have ha : 0 < (a:ℚ) := by exact_mod_cast hp.apos
  have hab : (a:ℚ) < b := by exact_mod_cast hp.alt
  have hb := B_pos ha hab
  have hs : 0 < (s:ℚ) := by exact_mod_cast (d.primes s (by simp)).pos
  have ht : 0 < (t:ℚ) := by exact_mod_cast (d.primes t (by simp)).pos
  obtain ⟨j,hj⟩ := d.eeven
  refine ⟨B a b*2^j/((a:ℚ)*s*t),by positivity,?_⟩
  unfold alpha beta Q
  rw [←sub_div,sub_sub_cancel,hv.Tval,hv.Nval,hv.Uval,hj,pow_add]
  field_simp
  <;> ring

theorem radical_frame :
    Triad.RadicalFrame (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) := by
  let x := alpha ((A:ℚ)/D) a b r s
  let y := beta ((A:ℚ)/D) a b r s
  obtain ⟨hb,hlt,hap,_⟩ := d.real_order hp
  have ha := hb.trans hlt
  have hc := ha.trans hap
  have sh := d.real_shape hp
  have : Fact w.Prime := ⟨d.primes w (by simp)⟩
  have : Fact q.Prime := ⟨d.primes q (by simp)⟩
  have pn := d.primes n (by simp)
  have : Fact n.Prime := ⟨pn⟩
  have hw : TraceParity w x 1 := by
    simpa [keyValue,columns] using d.column_w sh ha.ne' hb.ne' hc.ne' (1,0,0)
  have hqa : TraceParity q x 0 := by
    simpa [keyValue,columns] using d.column_q sh ha.ne' hb.ne' hc.ne' (1,0,0)
  have hqb : TraceParity q y 1 := by
    simpa [keyValue,columns] using d.column_q sh ha.ne' hb.ne' hc.ne' (0,1,0)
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
  have hnb : TraceParity n y 0 := by
    simpa [keyValue,columns,hn₀,hn₁,hn₂,hn₃,hn₆,hn₇,hn₈] using
      d.column_trace sh ha.ne' hb.ne' hc.ne' n (0,1,0)
  have hq₃ : padicValRat q s=0 := d.offValue 8 3 (by decide)
  have hq₄ : padicValRat q u=0 := d.offValue 8 4 (by decide)
  have hq₅ : padicValRat q n=0 := d.offValue 8 5 (by decide)
  have hq₆ : padicValRat q t=0 := d.offValue 8 6 (by decide)
  obtain ⟨z,hz,hg⟩ := d.gap_square_factor hp
  have hs := (d.primes s (by simp)).pos
  have hu := (d.primes u (by simp)).pos
  have ht := (d.primes t (by simp)).pos
  have hn := pn.pos
  refine Triad.radical_frame_of_parities hb hlt hw hqa hqb ?_ hna hnb ?_
  · refine ⟨padicValRat q z,?_⟩
    rw [hg]
    simp (disch := positivity) only [padicValRat.mul,padicValRat.pow,Nat.cast_two,
      hq₃,hq₄,hq₅,hq₆,add_zero]
  · refine ⟨padicValRat n z,?_⟩
    rw [hg]
    simp (disch := positivity) only [padicValRat.mul,padicValRat.pow,Nat.cast_two,
      hn₃,hn₄,hn₆,padicValRat.self pn.one_lt,add_zero]

#print axioms gap_square_factor
#print axioms radical_frame
end MovingData
end DotsLift.CrossPrime
