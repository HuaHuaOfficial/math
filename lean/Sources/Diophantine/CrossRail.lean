import DotsCrossGrid

/-! Transport in one prime direction.  At a private marker we may change a
    single local station and keep the complete old prime powers elsewhere.
    Repeated calls to the same fixed-selection theorem are used only to
    calibrate signs. The last call supplies all coordinates simultaneously. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {M p q e l₁ l₂ pB pJ pI pH : ℕ}
variable {A D a b r s x y : ℤ}

theorem rail_exists (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (e : ℕ) :
    ∃ M : ℕ, Rail A D a b e l₁ l₂ M := by
  let d := D.natAbs
  let g := (mGuard A D a b).natAbs
  let R := 16*d*l₁*l₂*2^e*g
  have hd : d ≠ 0 := Int.natAbs_ne_zero.mpr h.Dpos.ne'
  have hg : g ≠ 0 := Int.natAbs_ne_zero.mpr h.guard
  have hi := hl.l₁prime.ne_zero
  have hj := hl.l₂prime.ne_zero
  have hR : 0 < R := by unfold R; positivity
  have hdiv : R ∣ R^2 := dvd_pow_self R (by decide : 2 ≠ 0)
  have hrate : ∀ j, movingFactors D e l₁ l₂ j ∣ R := by
    have hm : 16*d*l₁*l₂ ∣ R := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rintro (_|j)
    · exact (show 16*d ∣ 16*d*l₁*l₂ from ⟨l₁*l₂,by ring⟩).trans hm
    · fin_cases j
      · exact one_dvd _
      · exact one_dvd _
      · change 2^e ∣ R
        exact ⟨16*d*l₁*l₂*g, by unfold R; ring⟩
      · exact one_dvd _
      · exact (show d ∣ 16*d*l₁*l₂ from ⟨16*l₁*l₂,by ring⟩).trans hm
      · exact hm
  refine ⟨R^2,pow_pos hR _,?_,?_,?_,?_,?_,?_⟩
  · exact dvd_trans (show 8 ∣ R from ⟨2*d*l₁*l₂*2^e*g,by unfold R; ring⟩) hdiv
  · rw [Int.dvd_natCast,Int.natAbs_mul,Int.natAbs_mul]
    exact dvd_trans (show 4*d*g ∣ R from ⟨4*l₁*l₂*2^e,by unfold R; ring⟩) hdiv
  · exact dvd_trans (show l₁ ∣ R from ⟨16*d*l₂*2^e*g,by unfold R; ring⟩) hdiv
  · exact dvd_trans (show l₂ ∣ R from ⟨16*d*l₁*2^e*g,by unfold R; ring⟩) hdiv
  · intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have hb : p ∣ R := hp'.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hp).2.1
    have h2 : p ∣ 2 → p=2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
    unfold R at hb
    simp only [hp'.dvd_mul] at hb
    rcases hb with ((((h16|hD)|hu)|hv)|he)|hG
    · exact Or.inl (h2 (hp'.dvd_of_dvd_pow (show p ∣ 2^4 from h16)))
    · exact Or.inr (Or.inr (Or.inr ((Int.natCast_dvd.mpr hD).trans
        ⟨A*a*b*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩)))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp' hl.l₁prime).mp hu))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp' hl.l₂prime).mp hv)))
    · exact Or.inl (h2 (hp'.dvd_of_dvd_pow he))
    · exact Or.inr (Or.inr (Or.inr (Int.natCast_dvd.mpr hG)))
  · intro j
    refine ⟨fun hz => hR.ne' (by simpa [hz] using hrate j),(hrate j).trans hdiv,?_⟩
    intro p hp
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
    rw [sq]
    exact mul_dvd_mul (hp'.dvd_of_dvd_pow hd') (hrate j)

theorem Seen.station (g : Rail A D a b e l₁ l₂ M)
    (h : MovingPlan A D a b pB pJ pI pH) {z : Probe}
    (hz : Seen A D a b e l₁ l₂ z) (hp : p ∈ M.primeFactors) :
    Station A D a b e l₁ l₂ p z.r z.s := by
  obtain ⟨u,n,w,q,hz⟩ := hz
  have hp' := (Nat.mem_primeFactors.mp hp).1
  constructor
  · have fresh : ∀ i ∈ [z.r,z.s,u,n,z.t,w,q], ¬ (p:ℤ) ∣ (i:ℤ) := by
      intro i hi hd
      have hi' : i ∈ [l₁,l₂,z.r,z.s,u,n,z.t,w,q] :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
      have eq := (Nat.prime_dvd_prime_iff_eq hp' (hz.primes _ hi')).mp
        (Int.natCast_dvd_natCast.mp hd)
      rcases g.old p hp with hp₂|hp₁|hp₂|hp₃
      · have hb : (2:ℤ) ∣ b := ⟨b/2,by have := h.b8; omega⟩
        apply hz.fresh _ hi'
        rw [← eq,hp₂]
        exact hb.trans ⟨A*D*a*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,
          by unfold mGuard; ring⟩
      · exact (List.nodup_cons.mp hz.distinct).1 (List.mem_cons_of_mem _
          (show l₁ ∈ [z.r,z.s,u,n,z.t,w,q] from hp₁ ▸ eq.symm ▸ hi))
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hz.distinct).2).1
          (show l₂ ∈ [z.r,z.s,u,n,z.t,w,q] from hp₂ ▸ eq.symm ▸ hi)
      · exact hz.fresh _ hi' (eq ▸ hp₃)
    let f : Slot 6 → ℕ := fun j => match j with
      | none => q
      | some i => ![z.r,z.s,u,n,z.t,w] i
    have val : ∀ j, V (moving A D a b) (z.r:ℤ) (z.s:ℤ) j =
        (movingFactors D e l₁ l₂ j : ℤ) * f j := by
      intro j
      rw [moving_value]
      rcases j with _|i
      · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos h.Dpos,f] using hz.qeq
      · fin_cases i
        · simp [movingFactors,f]
        · simp [movingFactors,f]
        · simpa [movingFactors,f] using hz.ueq
        · simpa [movingFactors,f] using hz.neq
        · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos h.Dpos,f] using hz.teq
        · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos h.Dpos,f] using hz.weq
    intro j
    rw [val]
    apply share_exact hp' (g.rates j).1 (fresh _ _)
    rcases j with _|i
    · simp [f]
    · fin_cases i <;> simp [f]
  · exact fun _ => ⟨hz.signs.r8,hz.signs.s8⟩
  · intro h₁; subst p; exact hz.signs.l₁U
  · intro h₂; subst p; exact hz.signs.l₂U
  · exact hz.signs.nonsplit p hp'

theorem Seen.price {z : Probe} (hz : Seen A D a b e l₁ l₂ z) :
    mT A D a b z.r z.s = D*z.t := by
  obtain ⟨_,_,_,_,h⟩ := hz
  exact h.teq

theorem Rail.adjust (g : Rail A D a b e l₁ l₂ M)
    (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (ho : FullRoom A D a b e l₁ l₂)
    (hc : NarrowSelection 6)
    (hp : p.Prime) (hp₀ : 43 < p) (hd : ¬ (p:ℤ) ∣ D)
    (hpat : (p:ℤ) ∣ mGuard A D a b)
    {z : Probe} (hz : Seen A D a b e l₁ l₂ z) (hx : Station A D a b e l₁ l₂ p x y) :
    ∃ z' : Probe, Seen A D a b e l₁ l₂ z' ∧ Pivot (mGuard A D a b) p z z' ∧
      J(z'.r | p) = J(x | p) ∧ J(z'.s | p) = J(y | p) ∧
      J(z'.t | p) = J(mT A D a b x y*D | p) := by
  let f := fun i : ℕ => if i=p then x else (z.r:ℤ)
  let k := fun i : ℕ => if i=p then y else (z.s:ℤ)
  have hlc : ∀ i ∈ M.primeFactors, Station A D a b e l₁ l₂ i (f i) (k i) := by
    intro i hi
    by_cases he : i=p
    · subst i; simpa only [f,k,if_true] using hx
    · simpa only [f,k,if_neg he] using Seen.station g h hz hi
  obtain ⟨z',hz',hc'⟩ := g.sample hl h ho hc f k hlc
  have freeze : ∀ c : ℤ, c ∣ mGuard A D a b → ¬ (p:ℤ) ∣ c →
      (z.r:ℤ) ≡ z'.r [ZMOD D*(4*c)] ∧ (z.s:ℤ) ≡ z'.s [ZMOD D*(4*c)] := by
    intro c hh hu
    have hmd : D*(4*c) ∣ (M:ℤ) := by
      apply dvd_trans _ g.fence
      obtain ⟨j,hj⟩ := hh
      exact ⟨j,by rw [hj]; ring⟩
    have pp := Nat.prime_iff_prime_int.mp hp
    have h4 : ¬ (p:ℤ) ∣ 4 := by
      intro hm
      have hd' : p ∣ 4 := by exact_mod_cast hm
      have := Nat.le_of_dvd (by decide : 0 < 4) hd'
      omega
    have field : ∀ i ∈ M.primeFactors, (i:ℤ) ∣ D*(4*c) →
        (z.r:ℤ) ≡ z'.r [ZMOD powerAt M i] ∧ (z.s:ℤ) ≡ z'.s [ZMOD powerAt M i] := by
      intro i hi h'
      have hh' : i ≠ p := by
        rintro rfl
        exact (pp.dvd_or_dvd h').elim hd (fun v => (pp.dvd_or_dvd v).elim h4 hu)
      obtain ⟨h₁,h₂⟩ := hc' i hi
      simpa only [f,k,if_neg hh'] using And.intro h₁.symm h₂.symm
    exact ⟨local_to_mod g.pos.ne' hmd (fun i hi h' => (field i hi h').1),
      local_to_mod g.pos.ne' hmd (fun i hi h' => (field i hi h').2)⟩
  obtain ⟨hr,hs⟩ := hc' p (g.includes hp hpat)
  have hr' : (z'.r:ℤ) ≡ x [ZMOD p] := by
    simpa only [f,if_true] using at_mod (g.includes hp hpat) hr
  have hs' : (z'.s:ℤ) ≡ y [ZMOD p] := by
    simpa only [k,if_true] using at_mod (g.includes hp hpat) hs
  refine ⟨z',hz',⟨?_,?_,?_⟩,jacobiSym.mod_left' hr'.eq,jacobiSym.mod_left' hs'.eq,?_⟩
  · exact fun c hh hu => (freeze c hh hu).1.of_mul_left D
  · exact fun c hh hu => (freeze c hh hu).2.of_mul_left D
  · intro c hh hu
    apply Int.ModEq.mul_left_cancel' h.Dpos.ne'
    rw [← Seen.price hz,← Seen.price hz']
    exact ((freeze c hh hu).2.mul_left _).sub ((freeze c hh hu).1.mul_left _)
  · have hq : mT A D a b z'.r z'.s ≡ mT A D a b x y [ZMOD p] :=
      (hs'.mul_left _).sub (hr'.mul_left _)
    rw [← jacobiSym.mod_left' (hq.mul_right D).eq,Seen.price hz',
      jacobiSym.mul_left,jacobiSym.mul_left]
    rcases Jpm hp hd with hi|hi <;> rw [hi] <;> ring

#print axioms rail_exists
#print axioms Seen.station
#print axioms Rail.adjust
end DotsLift.CrossPrime