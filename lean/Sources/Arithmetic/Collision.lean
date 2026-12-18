import DotsRectangle

/-! Automatic removal of the exceptional equal-prime cases.
Primality of the norm quotient implies primitivity. At a fresh prime
the four linear directions and the norm-zero locus are then disjoint. -/

set_option autoImplicit false
namespace G5.AstraCollision
open DotsRaw DotsRectangle
variable {K N L A B C a b x y X U V W p : ℕ}

structure Bare (K L A B C a b x y X U V W : ℕ) : Prop where
  xc : x ≡ a [MOD L]
  yc : y ≡ b [MOD L]
  xp : X.Prime
  yp : y.Prime
  up : U.Prime
  vp : V.Prime
  wp : W.Prime
  xeq : x=A*X
  ueq : (x:ℤ)-y=U
  veq : (K:ℤ)*y-x=B*(V:ℤ)
  feq : F K x y=C*(W:ℤ)

theorem content_coprime {z : ℤ} {w : ℕ} (h : Content N A z)
    (ha : A ≠ 0) (he : z = (A:ℤ)*w) : N.Coprime w := by
  obtain ⟨u, hu, hunit⟩ := h
  have hn : (A:ℤ) ≠ 0 := by exact_mod_cast ha
  have heu : u = (w:ℤ) := mul_left_cancel₀ hn (hu.symm.trans he)
  apply Nat.coprime_of_dvd
  intro r hr hd hrw
  apply hunit r hr hd
  rw [heu]
  exact Int.natCast_dvd_natCast.mpr hrw

theorem outside (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) :
    N.Coprime (X*y*U*V*W) := by
  obtain ⟨hx,hy,hu,hv,hf⟩ := h.data x y s.xc s.yc
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨content_coprime hx h.a0 (by exact_mod_cast s.xeq),
    content_coprime hy one_ne_zero (by simp)⟩,
    content_coprime hu one_ne_zero (by simpa using s.ueq)⟩,
    content_coprime hv h.b0 s.veq⟩,content_coprime hf h.c0 s.feq⟩

/-- A simultaneous coordinate divisor gives a square divisor of the norm. -/
theorem primitive_at (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) (hp : p.Prime) (hn : ¬ p ∣ N) :
    ¬ (p ∣ x ∧ p ∣ y) := by
  rintro ⟨hx,hy⟩
  have ha : (p:ℤ) ∣ x := Int.natCast_dvd_natCast.mpr hx
  have hb : (p:ℤ) ∣ y := Int.natCast_dvd_natCast.mpr hy
  have hs : p^2 ∣ C*W := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_pow,Nat.cast_mul,← s.feq,pow_two]
    exact dvd_sub (mul_dvd_mul (dvd_sub ha hb)
      (dvd_sub (dvd_mul_of_dvd_right hb _) ha))
      (mul_dvd_mul (dvd_mul_of_dvd_right ha _) hb)
  have hc : p.Coprime C := hp.coprime_iff_not_dvd.mpr
    (fun he => hn (h.constants p hp (dvd_mul_of_dvd_right he _)))
  have hw : p^2 ∣ W := (hc.pow_left 2).dvd_of_dvd_mul_left hs
  have hd : p ∣ W := dvd_trans (dvd_pow_self p (by decide : 2≠0)) hw
  have he := (Nat.prime_dvd_prime_iff_eq hp s.wp).mp hd
  have hle := Nat.le_of_dvd s.wp.pos hw
  nlinarith [hp.two_le]

theorem primitive (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) : x.Coprime y := by
  have hy : N.Coprime y := by
    have hc := outside h s
    simp only [Nat.coprime_mul_iff_right] at hc
    exact hc.1.1.1.2
  apply Nat.coprime_of_dvd
  intro r hr hrx hry
  exact primitive_at h s hr (fun hn => DotsParity.coprime_free hr hy hn hry) ⟨hrx,hry⟩

theorem separate {k : Type*} [Field k] (z x y : k) (hz : z≠0) (hz1 : z-1≠0)
    (ht : (16:k)≠0) (ho : ¬(x=0 ∧ y=0)) :
    let u := x-y
    let v := z*y-x
    let w := u*v-16*x*y
    (x=0 → y≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (y=0 → u≠0 ∧ v≠0 ∧ w≠0) ∧ (u=0 → v≠0 ∧ w≠0) ∧ (v=0 → w≠0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro hx
    have hy : y≠0 := fun he => ho ⟨hx,he⟩
    simp [hx, hy, hz]
  · intro hy
    have hx : x≠0 := fun he => ho ⟨he,hy⟩
    simp [hy, hx]
  · intro hu
    have hxy := sub_eq_zero.mp hu
    have hy : y≠0 := fun he => ho ⟨hxy.trans he,he⟩
    have hx : x≠0 := by rw [hxy]; exact hy
    refine ⟨?_,?_⟩
    · rw [hxy,← sub_one_mul]
      exact mul_ne_zero hz1 hy
    · rw [hu,zero_mul,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht hx) hy)
  · intro hv
    have hxy := sub_eq_zero.mp hv
    have hy : y≠0 := fun he => ho ⟨by rw [← hxy,he,mul_zero],he⟩
    have hx : x≠0 := by rw [← hxy];exact mul_ne_zero hz hy
    rw [hv,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht hx) hy)

theorem separate_at (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) (hp : p.Prime) (hn : ¬p∣N) :
    (p=X → p≠y ∧ p≠U ∧ p≠V ∧ p≠W) ∧ (p=y → p≠U ∧ p≠V ∧ p≠W) ∧
    (p=U → p≠V ∧ p≠W) ∧ (p=V → p≠W) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ho : ¬p∣2*DotsPlan.old K := fun e => hn (h.cover p hp e)
  have hh : ¬p∣K*(K-1) := fun e => ho (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left e _) _) _)
  have hk : (K:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun e => hh (dvd_mul_of_dvd_left e _))
  have hk1 : (K:ZMod p)-1≠0 := by
    have hl : 1≤K := by have := h.low;omega
    rw [← Nat.cast_one (R:=ZMod p),← Nat.cast_sub hl]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun e => hh (dvd_mul_of_dvd_right e _))
  have ht : (16:ZMod p)≠0 := by
    have ht2 : (2:ZMod p)≠0 := by
      simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
        (fun e => ho (dvd_mul_of_dvd_left e _))
    rw [show (16:ZMod p)=2^4 by ring]
    exact pow_ne_zero _ ht2
  have hxy : ¬((x:ZMod p)=0 ∧ (y:ZMod p)=0) := by
    simpa only [ZMod.natCast_eq_zero_iff] using primitive_at h s hp hn
  obtain ⟨ex,ey,eu,ev⟩ := separate (K:ZMod p) x y hk hk1 ht hxy
  have x0 (e : p=X) : (x:ZMod p)=0 := by
    rw [s.xeq,← e,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have y0 (e : p=y) : (y:ZMod p)=0 := by rw [← e,ZMod.natCast_self]
  have u0 (e : p=U) : (x:ZMod p)-y=0 := by
    have hu := congrArg (fun n : ℤ => (n:ZMod p)) s.ueq
    push_cast at hu
    rw [hu,← e,ZMod.natCast_self]
  have v0 (e : p=V) : (K:ZMod p)*y-x=0 := by
    have hv := congrArg (fun n : ℤ => (n:ZMod p)) s.veq
    push_cast at hv
    rw [hv,← e,ZMod.natCast_self,mul_zero]
  have w0 (e : p=W) : ((x:ZMod p)-y)*((K:ZMod p)*y-x)-16*x*y=0 := by
    have hw := congrArg (fun n : ℤ => (n:ZMod p)) s.feq
    unfold F at hw
    push_cast at hw
    rw [hw,← e,ZMod.natCast_self,mul_zero]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e f => ev (v0 e) (w0 f)⟩
  · obtain ⟨hy,hu,hv,hw⟩ := ex (x0 e)
    exact ⟨mt y0 hy,mt u0 hu,mt v0 hv,mt w0 hw⟩
  · obtain ⟨hu,hv,hw⟩ := ey (y0 e)
    exact ⟨mt u0 hu,mt v0 hv,mt w0 hw⟩
  · obtain ⟨hv,hw⟩ := eu (u0 e)
    exact ⟨mt v0 hv,mt w0 hw⟩

theorem distinct (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) : [X,y,U,V,W].Nodup := by
  have hc := outside h s
  simp only [Nat.coprime_mul_iff_right] at hc
  obtain ⟨⟨⟨⟨hx,hy⟩,hu⟩,hv⟩,-⟩ := hc
  have hX := (separate_at h s s.xp (s.xp.coprime_iff_not_dvd.mp hx.symm)).1 rfl
  have hY := (separate_at h s s.yp (s.yp.coprime_iff_not_dvd.mp hy.symm)).2.1 rfl
  have hU := (separate_at h s s.up (s.up.coprime_iff_not_dvd.mp hu.symm)).2.2.1 rfl
  have hV := (separate_at h s s.vp (s.vp.coprime_iff_not_dvd.mp hv.symm)).2.2.2 rfl
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or,and_true,or_false]
  exact ⟨hX,hY,hU,hV⟩

theorem upgrade (h : RawLocal K N L A B C a b)
    (s : Bare K L A B C a b x y X U V W) :
    RawPrime K N L A B C a b x y X U V W :=
  ⟨s.xc,s.yc,s.xp,s.yp,s.up,s.vp,s.wp,distinct h s,outside h s,s.xeq,s.ueq,s.veq,s.feq⟩

end G5.AstraCollision
#print axioms G5.AstraCollision.outside
#print axioms G5.AstraCollision.primitive
#print axioms G5.AstraCollision.distinct
#print axioms G5.AstraCollision.upgrade
