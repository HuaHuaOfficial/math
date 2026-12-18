import DotsCrossMove
import Mathlib.Data.Int.ModEq

/-! H-Ex22: integral prices and conversion from a single joint
    prime sample. No change of the input forms between coordinates. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {A D a b : ℤ} {e l₁ l₂ r s u n t w q pB pJ pI pH : ℕ}

theorem MovingPlan.depth (h : MovingPlan A D a b pB pJ pI pH) :
    ∃ e : ℕ, Even e ∧ 12 ≤ e ∧ (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e := by
  obtain ⟨j,k,hk⟩ := h.high
  refine ⟨j+j+12, ⟨j+6,by omega⟩, by omega, k^2, ?_⟩
  rw [pow_add, pow_add]
  calc
    _ = 4096*((2:ℤ)^j*a)^2 := by ring
    _ = _ := by rw [hk]; ring

theorem mT_price (A D a b r s : ℤ) :
    mT A D a b r s + D*mC a b*mN a b r s = a^2*A*mB a b*(s-r) := by
  unfold mT mJ mI mN
  ring

theorem mP_price (A D a b r s : ℤ) :
    mP A D a b r s = b^2 * mT A D a b r s -
      mB a b*(mT A D a b r s + D*mC a b*mN a b r s) := by
  unfold mP mB
  ring

theorem price_common (hD : 0 < D)
    (he : (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e)
    (hU : (s:ℤ)-r = (2:ℤ)^e*u)
    (hN : mN a b r s = (n:ℤ))
    (hT : mT A D a b r s = D*t)
    (hP : mP A D a b r s = 16*D*l₁*l₂*w)
    (hQ : mQ A D a b r s = 16*D*q) :
    ∃ z : ℤ, t+mC a b*n = 4096*A*D*z ∧
      16*(l₁:ℤ)*l₂*w = b^2*t-mB a b*(4096*A*D*z) ∧
      16*(q:ℤ) = r*(16*(l₁:ℤ)*l₂*w)-mB a b^2*(2:ℤ)^e*u*n := by
  obtain ⟨k,hk⟩ := he
  have ht : D*(t+mC a b*n) = D*(4096*A*D*(k*mB a b*u)) := by
    calc
      _ = mT A D a b r s + D*mC a b*mN a b r s := by rw [hT,hN]; ring
      _ = a^2*(2:ℤ)^e*(A*mB a b*u) := by rw [mT_price,hU]; ring
      _ = _ := by rw [hk]; ring
  refine ⟨k*mB a b*u,mul_left_cancel₀ hD.ne' ht,?_,?_⟩
  · apply mul_left_cancel₀ hD.ne'
    calc
      _ = mP A D a b r s := by rw [hP]; ring
      _ = D*(b^2*t)-mB a b*(D*(t+mC a b*n)) := by rw [mP_price,hT,hN]; ring
      _ = _ := by rw [ht]; ring
  · apply mul_left_cancel₀ hD.ne'
    calc
      _ = mQ A D a b r s := by rw [hQ]; ring
      _ = _ := by rw [mQ,hP,hU,hN]; ring

private theorem odd8 (d : ℤ) (h : d % 2 = 1) : d^2 ≡ 1 [ZMOD 8] := by
  have h' : d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
  have he := (Int.mod_modEq d 8).symm.pow 2
  refine he.trans ?_
  rcases h' with h|h|h|h <;> norm_num [Int.ModEq,h]

private theorem cast8 (z : ℕ) (i : ℤ) (h : ((z % 8:ℕ):ℤ) = i) : (z:ℤ) ≡ i [ZMOD 8] := by
  unfold Int.ModEq; omega

theorem moving_eights (h : MovingPlan A D a b pB pJ pI pH)
    (he : (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e) (he' : 12 ≤ e)
    (hr : r%8=5) (hs : s%8=5) (h₁ : l₁%8=5) (h₂ : l₂%8=5)
    (hU : (s:ℤ)-r = (2:ℤ)^e*u)
    (hN : mN a b r s = (n:ℤ))
    (hT : mT A D a b r s = D*t)
    (hP : mP A D a b r s = 16*D*l₁*l₂*w)
    (hQ : mQ A D a b r s = 16*D*q) :
    n%8=3 ∧ t%8=7 ∧ w%8=7 ∧ q%8=3 := by
  obtain ⟨z,ht,hp,hq⟩ := price_common h.Dpos he hU hN hT hP hQ
  have hb := h.b8
  have hb' : b = 4*(b/4) := by omega
  have hb'' : b^2 ≡ 16 [ZMOD 128] := by
    have h₀ := (odd8 (b/4) (by omega)).mul_left' (c:=16)
    calc
      _ = 16*(b/4)^2 := by
        conv_lhs => rw [hb']
        ring
      _ ≡ _ [ZMOD 128] := by norm_num at h₀; exact h₀
  have hb₀ : b^2 ≡ 0 [ZMOD 8] := (hb''.of_dvd (by norm_num : (8:ℤ) ∣ 128)).trans (by decide)
  have ha := odd8 a h.odd
  have hr' := cast8 r 5 (by omega)
  have hs' := cast8 s 5 (by omega)
  have hn : (n:ℤ) ≡ 3 [ZMOD 8] := by
    rw [← hN,mN]
    exact ((hb₀.mul hs').sub (ha.mul hr')).trans (by decide)
  have hc : mC a b ≡ 3 [ZMOD 8] := (hb₀.add (ha.mul_left 3)).trans (by decide)
  have hz : 4096*A*D*z ≡ 0 [ZMOD 128] := by
    rw [Int.modEq_zero_iff_dvd]; exact ⟨32*A*D*z,by ring⟩
  have ht' : (t:ℤ) ≡ 7 [ZMOD 8] := by
    rw [eq_sub_of_add_eq ht]
    exact ((hz.of_dvd (by norm_num : (8:ℤ) ∣ 128)).sub (hc.mul hn)).trans (by decide)
  have hw : (l₁:ℤ)*l₂*w ≡ 7 [ZMOD 8] := by
    apply Int.ModEq.mul_left_cancel' (by decide : (16:ℤ) ≠ 0)
    rw [← mul_assoc,← mul_assoc,hp]
    have h₀ := (hb''.mul_right t).sub (hz.mul_left (mB a b))
    rw [mul_zero,sub_zero] at h₀
    exact h₀.trans (ht'.mul_left' (c:=16))
  have hw' : (w:ℤ) ≡ 7 [ZMOD 8] := by
    have hu : (l₁:ℤ)*l₂ ≡ 1 [ZMOD 8] :=
      ((cast8 l₁ 5 (by omega)).mul (cast8 l₂ 5 (by omega))).trans (by decide)
    have hm := (hu.mul_right w).symm.trans hw
    rwa [one_mul] at hm
  have hq' : (q:ℤ) ≡ 3 [ZMOD 8] := by
    apply Int.ModEq.mul_left_cancel' (by decide : (16:ℤ) ≠ 0)
    obtain ⟨k,hk⟩ := pow_dvd_pow (2:ℤ) (show 7 ≤ e by omega)
    have hh : mB a b^2*(2:ℤ)^e*u*n ≡ 0 [ZMOD 128] := by
      rw [Int.modEq_zero_iff_dvd,hk]
      exact ⟨mB a b^2*k*u*n, by ring⟩
    rw [hq]
    have hh' := (hr'.mul hw).trans (by decide : (5:ℤ)*7 ≡ 3 [ZMOD 8])
    have hq₀ := (hh'.mul_left' (c:=16)).sub hh
    rw [sub_zero] at hq₀
    rw [show (r:ℤ)*(16*l₁*l₂*w)=16*((r:ℤ)*(l₁*l₂*w)) by ring]
    exact hq₀
  unfold Int.ModEq at hn ht' hw' hq'
  omega

structure ExtraPrimes (A D a b : ℤ) (l₁ l₂ : ℕ) : Prop where
  l₁prime : l₁.Prime
  l₂prime : l₂.Prime
  diff : l₁ ≠ l₂
  l₁free : ¬ (l₁:ℤ) ∣ mGuard A D a b
  l₂free : ¬ (l₂:ℤ) ∣ mGuard A D a b
  l₁8 : l₁ % 8 = 5
  l₂8 : l₂ % 8 = 5
  l₁L : J(mL A D a b | l₁) = -1
  l₂L : J(mL A D a b | l₂) = -1

def NonSplitB (a b : ℤ) (r s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℤ) ∣ mB a b → J((r:ℤ)*s | p) = -1

structure SignedPair (a b : ℤ) (l₁ l₂ : ℕ) (r s : ℤ) : Prop where
  nonsplit : ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℤ) ∣ mB a b → J(r*s | p) = -1
  r8 : r % 8 = 5
  s8 : s % 8 = 5
  l₁U : J(s-r | l₁) = 1
  l₂U : J(s-r | l₂) = -1

structure SixMarks (A D a b : ℤ) (r s t : ℕ) : Prop where
  rJ : J(mJ A D a b*D | r) = -1
  sJ : J(mJ A D a b*D | s) = 1
  sI : J(mI A D a b*D | s) = -1
  sH : J(mH A D a b*D | s) = -1
  tL : J(mL A D a b | t) = -1
  tHI : J(mH A D a b*mI A D a b | t) = -1

structure Seven (A D a b : ℤ) (e l₁ l₂ r s u n t w q : ℕ) : Prop where
  primes : ∀ p ∈ [l₁,l₂,r,s,u,n,t,w,q], Nat.Prime p
  distinct : [l₁,l₂,r,s,u,n,t,w,q].Nodup
  fresh : ∀ p ∈ [l₁,l₂,r,s,u,n,t,w,q], ¬ (p:ℤ) ∣ mGuard A D a b
  signs : SignedPair a b l₁ l₂ r s
  ueq : (s:ℤ)-r = (2:ℤ)^e*u
  neq : mN a b r s = (n:ℤ)
  teq : mT A D a b r s = D*t
  weq : mP A D a b r s = 16*D*l₁*l₂*w
  qeq : mQ A D a b r s = 16*D*q

theorem Seven.finish (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂)
    (he : Even e) (he' : 12 ≤ e) (hd : (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e)
    (g : Seven A D a b e l₁ l₂ r s u n t w q) (m : SixMarks A D a b r s t) :
    MovingData A D a b e l₁ l₂ r s u n t w q := by
  have hr : r%8=5 := by have := g.signs.r8; omega
  have hs : s%8=5 := by have := g.signs.s8; omega
  obtain ⟨hn,ht,hw,hq⟩ := moving_eights h hd he' hr hs hl.l₁8 hl.l₂8 g.ueq g.neq
    g.teq g.weq g.qeq
  exact ⟨g.primes,g.distinct,g.fresh,he,he',hd,hl.l₁8,hl.l₂8,hr,hs,hn,ht,hw,hq,
    g.ueq,g.neq,g.teq,g.weq,g.qeq,hl.l₁L,hl.l₂L,g.signs.l₁U,g.signs.l₂U,
    m.rJ,m.sJ,m.sI,m.sH,m.tL,m.tHI⟩

def rays : List (Slot 6) :=
  [some 0,some 1,some 2,some 3,some 4,some 5,none]

structure Ready (A D a b : ℤ) (e l₁ l₂ : ℕ) (F : Frame 6) : Prop where
  adm : Admissible F
  shape : F.forms = moving A D a b
  factors : G F = movingFactors D e l₁ l₂
  guard : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ mGuard A D a b → p ∈ F.S
  l₁mem : l₁ ∈ F.S
  l₂mem : l₂ ∈ F.S
  local_signs : ∀ x y : ℤ, InClass F x y → SignedPair a b l₁ l₂ x y

theorem Ready.take (hs : NarrowSelection 6) (hD : 0 < D)
    (hl : ExtraPrimes A D a b l₁ l₂)
    {F : Frame 6} (h : Ready A D a b e l₁ l₂ F) :
    ∃ r s u n t w q : ℕ, Seven A D a b e l₁ l₂ r s u n t w q ∧ InClass F r s := by
  have hc : Coordinates F.forms := h.shape.symm ▸ moving_coordinates A D a b
  obtain ⟨B,x,y,f,H⟩ := hs F hc h.adm 0
  have val := H.value
  rw [h.shape,h.factors,moving_value] at val
  have hx : x = (f (some 0) : ℤ) := by simpa [movingFactors] using val (some 0)
  have hy : y = (f (some 1) : ℤ) := by simpa [movingFactors] using val (some 1)
  subst x; subst y
  have fresh : ∀ z ∈ rays.map f, z ∉ F.S ∧ Nat.Prime z ∧ ¬ (z:ℤ) ∣ mGuard A D a b := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨(H.fresh j).1,H.prime j,fun d => (H.fresh j).1 (h.guard _ (H.prime j) d)⟩
  have no1 : l₁ ∉ rays.map f := fun h1 => (fresh _ h1).1 h.l₁mem
  have no2 : l₂ ∉ rays.map f := fun h2 => (fresh _ h2).1 h.l₂mem
  have nd : (l₁ :: l₂ :: rays.map f).Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [hl.diff,no1],no2,(by decide : rays.Nodup).map H.distinct⟩
  have hall : ∀ z ∈ l₁ :: l₂ :: rays.map f, Nat.Prime z ∧ ¬ (z:ℤ) ∣ mGuard A D a b := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hl.l₁prime,hl.l₁free⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hl.l₂prime,hl.l₂free⟩
    exact (fresh _ hz).2
  refine ⟨f (some 0),f (some 1),f (some 2),f (some 3),f (some 4),f (some 5),f none,
    ⟨fun z hz => (hall z hz).1,nd,fun z hz => (hall z hz).2,
     h.local_signs _ _ H.congr,?_,?_,?_,?_,?_⟩,H.congr⟩
  · simpa [movingFactors] using val (some 2)
  · simpa [movingFactors] using val (some 3)
  · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos hD] using val (some 4)
  · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos hD] using val (some 5)
  · simpa [movingFactors,Int.natCast_natAbs,abs_of_pos hD] using val none

#print axioms MovingPlan.depth
#print axioms price_common
#print axioms moving_eights
#print axioms Seven.finish
#print axioms Ready.take
end DotsLift.CrossPrime