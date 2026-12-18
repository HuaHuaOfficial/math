import DotsCrossDials
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Choose

/-! H-Ex22: the finite lattice. Its local moduli are prime powers.
    The coefficients remain integral; even when p divides D we prescribe
    the exact valuation of each *uncancelled* value. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {M p q g e l₁ l₂ pB pJ pI pH : ℕ}
variable {A D a b r s x y : ℤ}

def powerAt (M p : ℕ) := p ^ M.factorization p

theorem gridCRT (M : ℕ) (f : ℕ → ℤ) :
    ∃ x : ℤ, ∀ p ∈ M.primeFactors, x ≡ f p [ZMOD powerAt M p] := by
  have pos : ∀ p, 0 < (powerAt M p : ℤ) := by
    intro p
    have hp : 0 < powerAt M p := Nat.ordProj_pos M p
    exact_mod_cast hp
  choose u _hle hu using fun p => Int.existsUnique_equiv_nat (f p) (pos p)
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset u (powerAt M) M.primeFactors
    (fun p _ => (Nat.ordProj_pos M p).ne') (by
      intro i hi j hj h
      exact Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp hi).1
        (Nat.mem_primeFactors.mp hj).1 h)
  exact ⟨z,fun p hp => (Int.natCast_modEq_iff.mpr (hz p hp)).trans (hu p)⟩

theorem local_to_mod (hM : M ≠ 0) {c : ℤ} (hc : c ∣ (M:ℤ))
    (h : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ c → x ≡ y [ZMOD powerAt M p]) :
    x ≡ y [ZMOD c] := by
  rw [← Int.modEq_natAbs,Int.modEq_iff_dvd,Int.natCast_dvd]
  have hm := Int.dvd_natCast.mp hc
  have hcn : c.natAbs ≠ 0 := fun e => hM (by simpa [e] using hm)
  by_cases hn : (y-x).natAbs = 0
  · rw [hn]; exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd hcn hn).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ c.natAbs
    · have hh := h p (Nat.mem_primeFactors.mpr ⟨hp,hd.trans hm,hM⟩) (Int.natCast_dvd.mpr hd)
      exact le_trans ((Nat.factorization_le_iff_dvd hcn hM).mpr hm p)
        ((hp.pow_dvd_iff_le_factorization hn).mp (Int.natCast_dvd.mp hh.dvd))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem local_transport (hp : p ∈ M.primeFactors) (hc : (p:ℤ)^e ∣ (M:ℤ))
    (h : x ≡ y [ZMOD powerAt M p]) : x ≡ y [ZMOD (p:ℤ)^e] := by
  obtain ⟨hp',_,hm⟩ := Nat.mem_primeFactors.mp hp
  have hh : p^e ∣ M := by exact_mod_cast hc
  have hu : p^e ∣ powerAt M p :=
    pow_dvd_pow p ((hp'.pow_dvd_iff_le_factorization hm).mp hh)
  apply Int.ModEq.of_dvd _ h
  exact_mod_cast hu

theorem at_mod (hp : p ∈ M.primeFactors) (h : x ≡ y [ZMOD powerAt M p]) :
    x ≡ y [ZMOD p] := by
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  simpa only [pow_one] using local_transport (e:=1) hp (by rw [pow_one]; exact_mod_cast hd) h

theorem V_modEq {k : ℕ} (F : Forms k) {m : ℤ} (hr : r ≡ x [ZMOD m])
    (hs : s ≡ y [ZMOD m]) (j : Slot k) :
    V F r s j ≡ V F x y j [ZMOD m] := by
  rcases j with _|i
  · simp only [V, Int.cast_id]
    exact (((hr.pow 2).mul_left F.a).add ((hr.mul_left F.b).mul hs)).add ((hs.pow 2).mul_left F.c)
  · simp only [V, Int.cast_id]
    exact (hr.mul_left (F.left i)).add (hs.mul_left (F.right i))

theorem copy_exact (h : ExactAt p e x)
    (hc : x ≡ y [ZMOD (p:ℤ)^(e+1)]) : ExactAt p e y := by
  have h₀ := hc.of_dvd (pow_dvd_pow (p:ℤ) (show e ≤ e+1 by omega))
  exact ⟨h₀.dvd_iff.mp h.1, fun h' => h.2 (hc.dvd_iff.mpr h')⟩

theorem share_exact (hp : p.Prime) (hg : g ≠ 0) (hu : ¬ (p:ℤ) ∣ x) :
    ExactAt p (g.factorization p) ((g:ℤ)*x) := by
  have h₀ : (p:ℤ)^(g.factorization p) ∣ (g:ℤ) := by
    exact_mod_cast (Nat.ordProj_dvd g p : p^g.factorization p ∣ g)
  obtain ⟨d,hd⟩ := h₀
  have h₁ : ¬ (p:ℤ) ∣ d := by
    rintro ⟨w,hw⟩
    have hu' : (p:ℤ)^(g.factorization p+1) ∣ (g:ℤ) :=
      ⟨w, by rw [hd,hw,pow_succ,mul_assoc]⟩
    exact Nat.pow_succ_factorization_not_dvd hg hp (by exact_mod_cast hu')
  have h₂ : (p:ℤ)^(g.factorization p) ≠ 0 :=
    pow_ne_zero _ (Nat.prime_iff_prime_int.mp hp).ne_zero
  constructor
  · exact ⟨d*x,by rw [← mul_assoc,← hd]⟩
  · rintro ⟨w,hw⟩
    have hq : (p:ℤ) ∣ d*x := by
      refine ⟨w,mul_left_cancel₀ h₂ ?_⟩
      rw [← mul_assoc,← hd,hw,pow_succ,mul_assoc]
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hq).elim h₁ hu

structure Rail (A D a b : ℤ) (e l₁ l₂ M : ℕ) : Prop where
  pos : 0 < M
  eight : 8 ∣ M
  fence : 4*D*mGuard A D a b ∣ (M:ℤ)
  first : l₁ ∣ M
  second : l₂ ∣ M
  old : ∀ p ∈ M.primeFactors, p=2 ∨ p=l₁ ∨ p=l₂ ∨ (p:ℤ) ∣ mGuard A D a b
  rates : ∀ j, movingFactors D e l₁ l₂ j ≠ 0 ∧
    movingFactors D e l₁ l₂ j ∣ M ∧
    ∀ p ∈ M.primeFactors, p * movingFactors D e l₁ l₂ j ∣ M

structure Station (A D a b : ℤ) (e l₁ l₂ p : ℕ) (r s : ℤ) : Prop where
  cost : ∀ j, ExactAt p ((movingFactors D e l₁ l₂ j).factorization p)
    (V (moving A D a b) r s j)
  mod8 : p = 2 → r % 8 = 5 ∧ s % 8 = 5
  first : p = l₁ → J(s-r | p) = 1
  second : p = l₂ → J(s-r | p) = -1
  nonsplit : p ≠ 2 → (p:ℤ) ∣ mB a b → J(r*s | p) = -1

theorem Rail.includes (g : Rail A D a b e l₁ l₂ M) (hp : p.Prime)
    (hd : (p:ℤ) ∣ mGuard A D a b) : p ∈ M.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd_natCast.mp
    ((hd.trans (dvd_mul_left _ _)).trans g.fence),g.pos.ne'⟩

theorem Station.transport (g : Rail A D a b e l₁ l₂ M)
    (hp : p ∈ M.primeFactors) (h : Station A D a b e l₁ l₂ p r s)
    (hx : r ≡ x [ZMOD powerAt M p]) (hy : s ≡ y [ZMOD powerAt M p]) :
    Station A D a b e l₁ l₂ p x y := by
  have hr := at_mod hp hx
  have hs := at_mod hp hy
  constructor
  · intro j
    apply copy_exact (h.cost j)
    apply local_transport hp _ (V_modEq _ hx hy _)
    have hd := (Nat.ordProj_dvd (movingFactors D e l₁ l₂ j) p :
      p ^ (movingFactors D e l₁ l₂ j).factorization p ∣ movingFactors D e l₁ l₂ j)
    rw [pow_succ',← Nat.cast_pow,← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr ((mul_dvd_mul_left p hd).trans ((g.rates j).2.2 p hp))
  · intro h₂
    subst p
    have hd : ((2:ℕ):ℤ)^3 ∣ (M:ℤ) := by exact_mod_cast g.eight
    have hh := local_transport hp hd hx
    have ht := local_transport hp hd hy
    obtain ⟨ha,hb⟩ := h.mod8 rfl
    unfold Int.ModEq at hh ht
    omega
  · intro h₁
    exact (jacobiSym.mod_left' (hs.sub hr).eq).symm.trans (h.first h₁)
  · intro h₂
    exact (jacobiSym.mod_left' (hs.sub hr).eq).symm.trans (h.second h₂)
  · intro h' h''
    exact (jacobiSym.mod_left' (hr.mul hs).eq).symm.trans (h.nonsplit h' h'')

def FullRoom (A D a b : ℤ) (e l₁ l₂ : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r s, Station A D a b e l₁ l₂ p r s

theorem Rail.factors (g : Rail A D a b e l₁ l₂ M) (j : Slot 6) :
    (∏ p ∈ M.primeFactors, p ^ (movingFactors D e l₁ l₂ j).factorization p) =
      movingFactors D e l₁ l₂ j := by
  let z := movingFactors D e l₁ l₂ j
  have hz := Nat.primeFactors_mono (g.rates j).2.1 g.pos.ne'
  refine Eq.trans (Finset.prod_subset hz ?_).symm
    (Nat.prod_primeFactors_pow_factorization (g.rates j).1).symm
  intro p hp h'
  have hv : ¬ p ∣ z := fun hv => h' (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,hv,(g.rates j).1⟩)
  exact (congrArg (fun i : ℕ => p^i) (Nat.factorization_eq_zero_of_not_dvd hv)).trans (pow_zero p)

theorem Rail.place (g : Rail A D a b e l₁ l₂ M) (hl : ExtraPrimes A D a b l₁ l₂)
    (h : MovingPlan A D a b pB pJ pI pH) (ho : FullRoom A D a b e l₁ l₂)
    (hv : ∀ p ∈ M.primeFactors, Station A D a b e l₁ l₂ p r s) :
    ∃ F : Frame 6, Ready A D a b e l₁ l₂ F ∧
      ∀ x y : ℤ, InClass F x y → r ≡ x [ZMOD M] ∧ s ≡ y [ZMOD M] := by
  obtain ⟨u₀,u₁,v₀,v₁,area,closure⟩ := h.box
  let F : Frame 6 := ⟨moving A D a b,u₀,u₁,v₀,v₁,M,r,s,M.primeFactors,
    fun p j => (movingFactors D e l₁ l₂ j).factorization p⟩
  have lift : ∀ x y : ℤ, InClass F x y → r ≡ x [ZMOD M] ∧ s ≡ y [ZMOD M] :=
    fun _ _ hv' => ⟨Int.modEq_iff_dvd.mpr hv'.1,Int.modEq_iff_dvd.mpr hv'.2⟩
  have pass : ∀ x y, InClass F x y → ∀ p ∈ M.primeFactors, Station A D a b e l₁ l₂ p x y := by
    intro x y hxy p hp
    have hd := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd M p)
    exact Station.transport g hp (hv p hp) ((lift x y hxy).1.of_dvd hd)
      ((lift x y hxy).2.of_dvd hd)
  have h₁ : l₁ ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hl.l₁prime,g.first,g.pos.ne'⟩
  have h₂ : l₂ ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hl.l₂prime,g.second,g.pos.ne'⟩
  have h₀ : 2 ∈ M.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 8) g.eight,g.pos.ne'⟩
  refine ⟨F,⟨⟨h.regular,area,closure,g.pos,?_,?_,?_,?_⟩,rfl,funext g.factors,
    fun _ => g.includes,h₁,h₂,?_⟩,lift⟩
  · exact fun _ => Nat.mem_primeFactors_of_ne_zero g.pos.ne'
  · intro p hp hp'
    have hx := (hv p hp).cost (some 0)
    have hr : ¬ (p:ℤ) ∣ r := by simpa [movingFactors,moving_value,ExactAt] using hx
    exact hr hp'.1
  · exact fun x y hxy p hp j => (pass x y hxy p hp).cost j
  · intro p hp hout
    obtain ⟨r',s',h'⟩ := ho p hp
    refine ⟨r',s',fun j => ?_⟩
    have hn : ¬ p ∣ movingFactors D e l₁ l₂ j := fun d =>
      hout (Nat.mem_primeFactors.mpr ⟨hp,d.trans (g.rates j).2.1,g.pos.ne'⟩)
    simpa only [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,pow_one] using (h'.cost j).2
  · intro x y hxy
    obtain ⟨hx,hy⟩ := (pass x y hxy 2 h₀).mod8 rfl
    refine ⟨?_,hx,hy,(pass x y hxy l₁ h₁).first rfl,(pass x y hxy l₂ h₂).second rfl⟩
    intro p hp h' hb
    have hd : (p:ℤ) ∣ mGuard A D a b := hb.trans
      ⟨A*D*a*b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩
    exact (pass x y hxy p (g.includes hp hd)).nonsplit h' hb

theorem Rail.sample (g : Rail A D a b e l₁ l₂ M) (hl : ExtraPrimes A D a b l₁ l₂)
    (h : MovingPlan A D a b pB pJ pI pH) (ho : FullRoom A D a b e l₁ l₂)
    (hc : NarrowSelection 6) (f k : ℕ → ℤ)
    (hf : ∀ p ∈ M.primeFactors, Station A D a b e l₁ l₂ p (f p) (k p)) :
    ∃ z : Probe, Seen A D a b e l₁ l₂ z ∧
      ∀ p ∈ M.primeFactors, (z.r:ℤ) ≡ f p [ZMOD powerAt M p] ∧
        (z.s:ℤ) ≡ k p [ZMOD powerAt M p] := by
  obtain ⟨r,hr⟩ := gridCRT M f
  obtain ⟨s,hs⟩ := gridCRT M k
  obtain ⟨F,hF,hxy⟩ := g.place (r:=r) (s:=s) hl h ho
    (fun p hp => Station.transport g hp (hf p hp) (hr p hp).symm (hs p hp).symm)
  obtain ⟨r',s',u,n,t,w,q,hs',hz⟩ := hF.take hc h.Dpos hl
  obtain ⟨hr',hs''⟩ := hxy _ _ hz
  refine ⟨⟨r',s',t⟩,⟨u,n,w,q,hs'⟩,?_⟩
  intro p hp
  have hd := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd M p)
  exact ⟨(hr'.symm.of_dvd hd).trans (hr p hp),(hs''.symm.of_dvd hd).trans (hs p hp)⟩

theorem Rail.start (g : Rail A D a b e l₁ l₂ M) (hl : ExtraPrimes A D a b l₁ l₂)
    (h : MovingPlan A D a b pB pJ pI pH) (ho : FullRoom A D a b e l₁ l₂)
    (hc : NarrowSelection 6) :
    ∃ z : Probe, Seen A D a b e l₁ l₂ z := by
  have hv : ∀ p ∈ M.primeFactors, ∃ x y, Station A D a b e l₁ l₂ p x y :=
    fun p hp => ho p (Nat.mem_primeFactors.mp hp).1
  choose! x y hxy using hv
  obtain ⟨z,hz,_⟩ := g.sample hl h ho hc x y hxy
  exact ⟨z,hz⟩

#print axioms gridCRT
#print axioms local_to_mod
#print axioms share_exact
#print axioms Rail.start
end DotsLift.CrossPrime