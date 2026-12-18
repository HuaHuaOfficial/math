import DotsCrossFrame

/-! Character allocation on the four private odd primes. We tune J on
    both coordinates, I on the second, L on T, and H and H/I on s,T.
    In particular the I-place can alter the last target; the H-place
    is chosen after it and restores the prescribed symbol. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {A D a b G c d x y : ℤ} {p e l₁ l₂ r s u n t w q pB pJ pI pH : ℕ}

def PM (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem Jpm (h : p.Prime) (hx : ¬ (p:ℤ) ∣ x) : PM J(x | p) := by
  letI : Fact p.Prime := ⟨h⟩
  have hx' : (x : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p hx'

theorem mPrivate.held (h : mPrivate x y p) (hc : c ∣ y) : ¬ (p:ℤ) ∣ c :=
  fun hd => h.2.2.2 (hd.trans hc)

theorem mPrivate.exact_mul (h : mPrivate x y p) (hd : d ∣ y) :
    ExactAt p 1 (x*d) := by
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp h.1
  obtain ⟨k,hk⟩ := h.2.2.1.1
  rw [pow_one] at hk
  have hk' : ¬ (p:ℤ) ∣ k := by
    rintro ⟨z,hz⟩
    apply h.2.2.1.2
    exact ⟨z, by rw [hk,hz]; ring⟩
  constructor
  · exact ⟨k*d,by rw [hk]; ring⟩
  · rintro ⟨z,hz⟩
    have hh : (p:ℤ) ∣ k*d := by
      refine ⟨z,mul_left_cancel₀ hp.ne_zero ?_⟩
      calc
        _ = x*d := by rw [hk]; ring
        _ = _ := by rw [hz]; ring
    exact (hp.dvd_or_dvd hh).elim hk' (h.held hd)

def Holds (G : ℤ) (p r s : ℕ) : Prop :=
  ∀ c : ℤ, c ∣ G → ¬ (p:ℤ) ∣ c → (r:ℤ) ≡ s [ZMOD 4*c]

theorem Holds.low (h : Holds G p r s) (hp : p.Prime) : r%4=s%4 := by
  have hu : ¬ (p:ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  have hh := h 1 (one_dvd _) hu
  unfold Int.ModEq at hh
  omega

theorem Holds.keep (h : Holds G p r s) (hp : p.Prime)
    (hr : Odd r) (hc : c ∣ G) (hd : ¬ (p:ℤ) ∣ c) : J(c | s) = J(c | r) := by
  have h₄ := h.low hp
  have hs : Odd s := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hr; omega)
  have h₀ : (r:ℤ) ≡ s [ZMOD ((4*c.natAbs:ℕ):ℤ)] := by
    simpa only [Int.natAbs_mul,show (4:ℤ).natAbs = 4 by decide] using
      (Int.modEq_natAbs.mpr (h c hc hd))
  have hh : r%(4*c.natAbs)=s%(4*c.natAbs) := Int.natCast_modEq_iff.mp h₀
  rw [jacobiSym.mod_right c hs, jacobiSym.mod_right c hr, hh]

/-- At a private prime there is one locally specifiable sign giving the
    desired global Jacobi symbol, independent of all later coordinates. -/
theorem determine (hp : p.Prime) (hp2 : 2 < p) (hc : c ∣ G)
    (he : ExactAt p 1 c) (hr : Nat.Prime r) (hr' : Odd r)
    (hu : ¬ (r:ℤ) ∣ G) (hy : PM y) :
    ∃ x : ℤ, PM x ∧ ∀ s : ℕ, Holds G p r s → J(s | p) = x → J(c | s) = y := by
  obtain ⟨d,hd⟩ := he.1
  rw [pow_one] at hd
  have hd' : ¬ (p:ℤ) ∣ d := by
    rintro ⟨z,hz⟩
    exact he.2 ⟨z, by rw [hd,hz]; ring⟩
  have hG : d ∣ G := (show d ∣ c from ⟨p, by rw [hd,mul_comm]⟩).trans hc
  have hv := Jpm hr (fun e => hu (e.trans hG))
  have hpo : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let g := J(d | r) * y
  let x := if p % 4 = 3 ∧ r % 4 = 3 then -g else g
  refine ⟨x,?_,?_⟩
  · unfold x g
    rcases hv with h|h <;> rcases hy with h'|h' <;>
      simp only [h,h'] <;> split <;> norm_num [PM]
  intro s hs hes
  have hs₄ := hs.low hp
  have hs₂ : s%2=1 := by have := Nat.odd_iff.mp hr'; omega
  have h₀ : J(p | s) = g := by
    rw [← jacobiSym.quadratic_reciprocity_if hpo hs₂,← hs₄,hes]
    unfold x
    split <;> simp_all only [neg_neg]
  rw [hd,jacobiSym.mul_left,h₀,hs.keep hp hr' hG hd']
  unfold g
  rcases hv with h|h <;> rw [h] <;> ring

structure Probe where
  r : ℕ
  s : ℕ
  t : ℕ

def Seen (A D a b : ℤ) (e l₁ l₂ : ℕ) (z : Probe) : Prop :=
  ∃ u n w q : ℕ, Seven A D a b e l₁ l₂ z.r z.s u n z.t w q

structure Pivot (G : ℤ) (p : ℕ) (x y : Probe) : Prop where
  r : Holds G p x.r y.r
  s : Holds G p x.s y.s
  t : Holds G p x.t y.t

structure Dials (A D a b : ℤ) (e l₁ l₂ pB pJ pI pH : ℕ) : Prop where
  start : ∃ z : Probe, Seen A D a b e l₁ l₂ z
  Jpair : ∀ z : Probe, Seen A D a b e l₁ l₂ z → ∀ i j, PM i → PM j →
    ∃ y : Probe, Seen A D a b e l₁ l₂ y ∧ Pivot (mGuard A D a b) pJ z y ∧
      J(y.r | pJ) = i ∧ J(y.s | pJ) = j
  Iscale : ∀ z : Probe, Seen A D a b e l₁ l₂ z → ∀ j, PM j →
    ∃ y : Probe, Seen A D a b e l₁ l₂ y ∧ Pivot (mGuard A D a b) pI z y ∧
      J(y.s | pI) = j
  Bscale : ∀ z : Probe, Seen A D a b e l₁ l₂ z → ∀ j, PM j →
    ∃ y : Probe, Seen A D a b e l₁ l₂ y ∧ Pivot (mGuard A D a b) pB z y ∧
      J(y.t | pB) = j
  Hpair : ∀ z : Probe, Seen A D a b e l₁ l₂ z → ∀ i j, PM i → PM j →
    ∃ y : Probe, Seen A D a b e l₁ l₂ y ∧ Pivot (mGuard A D a b) pH z y ∧
      J(y.s | pH) = i ∧ J(y.t | pH) = j

def PrimeOld (G : ℤ) (r : ℕ) : Prop := r.Prime ∧ Odd r ∧ ¬ (r:ℤ) ∣ G

theorem Seen.prime (h : MovingPlan A D a b pB pJ pI pH) {z : Probe}
    (hz : Seen A D a b e l₁ l₂ z) :
    PrimeOld (mGuard A D a b) z.r ∧ PrimeOld (mGuard A D a b) z.s ∧
      PrimeOld (mGuard A D a b) z.t := by
  obtain ⟨u,n,w,q,hz⟩ := hz
  have h2 : (2:ℤ) ∣ mGuard A D a b := by
    have hb := h.b8
    obtain ⟨k,hk⟩ := (show (2:ℤ) ∣ b from ⟨b/2,by omega⟩)
    refine ⟨A*D*a*k*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,?_⟩
    unfold mGuard
    rw [hk]
    ring
  have f : ∀ v ∈ [l₁,l₂,z.r,z.s,u,n,z.t,w,q], PrimeOld (mGuard A D a b) v := by
    intro v hv
    have hf := hz.fresh v hv
    exact ⟨hz.primes v hv,(hz.primes v hv).odd_of_ne_two
      (fun e' => hf (by rw [e']; exact h2)),hf⟩
  exact ⟨f _ (by simp),f _ (by simp),f _ (by simp)⟩

theorem PrimeOld.pick (h : PrimeOld G r) (hp : p.Prime)
    (hp2 : 43 < p) (hc : c ∣ G) (he : ExactAt p 1 c) (hy : PM y) :
    ∃ x : ℤ, PM x ∧ ∀ s : ℕ, Holds G p r s → J(s | p) = x → J(c | s) = y :=
  determine hp (by omega) hc he h.1 h.2.1 h.2.2 hy

theorem Dials.solve (h : MovingPlan A D a b pB pJ pI pH)
    (c : Dials A D a b e l₁ l₂ pB pJ pI pH) :
    ∃ z : Probe, Seen A D a b e l₁ l₂ z ∧ SixMarks A D a b z.r z.s z.t := by
  have dj : mJ A D a b*D ∣ mGuard A D a b :=
    ⟨A*a*b*mB a b*mC a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩
  have di : mI A D a b*D ∣ mGuard A D a b :=
    ⟨A*a*b*mB a b*mC a b*mJ A D a b*mH A D a b,by unfold mGuard; ring⟩
  have dl : mL A D a b ∣ mGuard A D a b :=
    ⟨a*b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard mL; ring⟩
  have dh : mH A D a b*D ∣ mGuard A D a b :=
    ⟨A*a*b*mB a b*mC a b*mJ A D a b*mI A D a b,by unfold mGuard; ring⟩
  have dh' : mH A D a b*mI A D a b ∣ mGuard A D a b :=
    ⟨A*D*a*b*mB a b*mC a b*mJ A D a b,by unfold mGuard; ring⟩
  have ej := h.markJ.exact_mul (show D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mI A D a b*mH A D a b,by ring⟩)
  have ei := h.markI.exact_mul (show D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mJ A D a b*mH A D a b,by ring⟩)
  have el : ExactAt pB 1 (mL A D a b) := by
    rw [mL, mul_assoc, mul_assoc]
    exact h.markB.exact_mul ⟨a*b*mJ A D a b*mI A D a b*mH A D a b,by ring⟩
  have eh := h.markH.exact_mul (show D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mJ A D a b*mI A D a b,by ring⟩)
  have eh' := h.markH.exact_mul (show mI A D a b ∣ _ from
    ⟨A*D*a*b*mB a b*mC a b*mJ A D a b,by ring⟩)
  obtain ⟨z₀,h₀⟩ := c.start
  obtain ⟨r₀,s₀,_⟩ := Seen.prime h h₀
  obtain ⟨i,hi,f⟩ := r₀.pick h.markJ.1 h.markJ.2.1 dj ej (Or.inr rfl : PM (-1))
  obtain ⟨j,hj,g⟩ := s₀.pick h.markJ.1 h.markJ.2.1 dj ej (Or.inl rfl : PM 1)
  obtain ⟨z₁,h₁,w₁,fi,gj⟩ := c.Jpair z₀ h₀ i j hi hj
  have fr := f z₁.r w₁.r fi
  have gs := g z₁.s w₁.s gj
  obtain ⟨r₁,s₁,_⟩ := Seen.prime h h₁
  obtain ⟨k,hk,o⟩ := s₁.pick h.markI.1 h.markI.2.1 di ei (Or.inr rfl : PM (-1))
  obtain ⟨z₂,h₂,w₂,ok⟩ := c.Iscale z₁ h₁ k hk
  have os := o z₂.s w₂.s ok
  have nj₂ := h.markI.held (show mJ A D a b*D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mH A D a b,by ring⟩)
  have fr₂ := (w₂.r.keep h.markI.1 r₁.2.1 dj nj₂).trans fr
  have gs₂ := (w₂.s.keep h.markI.1 s₁.2.1 dj nj₂).trans gs
  obtain ⟨r₂,s₂,t₂⟩ := Seen.prime h h₂
  obtain ⟨l,hl,y⟩ := t₂.pick h.markB.1 h.markB.2.1 dl el (Or.inr rfl : PM (-1))
  obtain ⟨z₃,h₃,w₃,yl⟩ := c.Bscale z₂ h₂ l hl
  have yt := y z₃.t w₃.t yl
  have nj₃ := h.markB.held (show mJ A D a b*D ∣ _ from
    ⟨A*a*b*mC a b*mI A D a b*mH A D a b,by ring⟩)
  have ni₃ := h.markB.held (show mI A D a b*D ∣ _ from
    ⟨A*a*b*mC a b*mJ A D a b*mH A D a b,by ring⟩)
  have fr₃ := (w₃.r.keep h.markB.1 r₂.2.1 dj nj₃).trans fr₂
  have gs₃ := (w₃.s.keep h.markB.1 s₂.2.1 dj nj₃).trans gs₂
  have os₃ := (w₃.s.keep h.markB.1 s₂.2.1 di ni₃).trans os
  obtain ⟨r₃,s₃,t₃⟩ := Seen.prime h h₃
  obtain ⟨v,hv,a₁⟩ := s₃.pick h.markH.1 h.markH.2.1 dh eh (Or.inr rfl : PM (-1))
  obtain ⟨w,hw,a₂⟩ := t₃.pick h.markH.1 h.markH.2.1 dh' eh' (Or.inr rfl : PM (-1))
  obtain ⟨z₄,h₄,w₄,b₁,b₂⟩ := c.Hpair z₃ h₃ v w hv hw
  have nj₄ := h.markH.held (show mJ A D a b*D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mI A D a b,by ring⟩)
  have ni₄ := h.markH.held (show mI A D a b*D ∣ _ from
    ⟨A*a*b*mB a b*mC a b*mJ A D a b,by ring⟩)
  have nl₄ := h.markH.held (show mL A D a b ∣ _ from
    ⟨a*b*mJ A D a b*mI A D a b,by unfold mL; ring⟩)
  exact ⟨z₄,h₄,(w₄.r.keep h.markH.1 r₃.2.1 dj nj₄).trans fr₃,
    (w₄.s.keep h.markH.1 s₃.2.1 dj nj₄).trans gs₃,
    (w₄.s.keep h.markH.1 s₃.2.1 di ni₄).trans os₃,a₁ _ w₄.s b₁,
    (w₄.t.keep h.markH.1 t₃.2.1 dl nl₄).trans yt,a₂ _ w₄.t b₂⟩

theorem Dials.read (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (he : Even e) (he' : 12 ≤ e)
    (hd : (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e)
    (c : Dials A D a b e l₁ l₂ pB pJ pI pH) :
    ∃ r s u n t w q : ℕ, MovingData A D a b e l₁ l₂ r s u n t w q ∧ NonSplitB a b r s := by
  obtain ⟨z,⟨u,n,w,q,z₀⟩,zs⟩ := c.solve h
  exact ⟨z.r,z.s,u,n,z.t,w,q,z₀.finish h hl he he' hd zs,z₀.signs.nonsplit⟩

#print axioms determine
#print axioms Dials.solve
#print axioms Dials.read
end DotsLift.CrossPrime