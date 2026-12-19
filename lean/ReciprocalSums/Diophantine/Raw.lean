import ReciprocalSums.Diophantine.Scaled

/-! Exact content of all five unscaled integral forms on a common modulus.
    y carries no fixed factor; the x-congruence is imposed modulo
    (2Md²)N³, not merely N³. -/
namespace ReciprocalSums.Diophantine.Raw
open ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Scaled
variable {K M k d Q N a b X Y L A B C U V W : ℕ}

def F (K x y : ℕ) : ℤ := ((x:ℤ)-y)*(K*(y:ℤ)-x)-16*x*y
def Cx (M d : ℕ) := 2*M*d^2

/-- Each remaining quotient is an integer unit simultaneously at all primes
    of N. This includes its nonvanishing because 2 divides N. -/
def Content (N C : ℕ) (z : ℤ) : Prop :=
  ∃ w : ℤ, z=(C:ℤ)*w ∧ ∀ r : ℕ, r.Prime → r∣N → ¬(r:ℤ)∣w

/-- Local data in the original x,y plane with common modulus L.
    A,B,C are respectively the contents of x, Ky-x and F. -/
structure RawLocal (K N L A B C a b : ℕ) : Prop where
  low : 32≤K
  four : 4∣K
  n0 : N≠0
  l0 : L≠0
  a0 : A≠0
  b0 : B≠0
  c0 : C≠0
  cover : ∀ r : ℕ, r.Prime → r∣2*old K → r∣N
  primes : ∀ r : ℕ, r.Prime → (r∣N ↔ r∣L)
  constants : ∀ r : ℕ, r.Prime → r∣A*B*C → r∣N
  data : ∀ x y : ℕ, x ≡ a [MOD L] → y ≡ b [MOD L] →
    Content N A x ∧ Content N 1 y ∧ Content N 1 ((x:ℤ)-y) ∧
    Content N B (K*(y:ℤ)-x) ∧ Content N C (F K x y)

theorem content_phi (h : Admissible K M k d Q N a b)
    (hlocal : ∀ r : ℕ, r.Prime → r∣N → AtPrime M k d Q X Y r) :
    Content N Q (phi M k d X Y) := by
  have hd : (Q:ℤ)∣phi M k d X Y := by
    rw [Int.natCast_dvd]
    apply dvd_support h.qfree
    intro r hr hd
    have hn := h.support r hr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ((hlocal r hr hn).probe hd).1
  obtain ⟨w,hw⟩ := hd
  refine ⟨w,hw,?_⟩
  intro r hr hn hrw
  by_cases hrQ : r∣Q
  · apply ((hlocal r hr hn).probe hrQ).2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,hw,Nat.cast_pow,pow_two]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hrQ) hrw
  apply (hlocal r hr hn).old hrQ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,hw]
  exact dvd_mul_of_dvd_right hrw _

theorem full_content (h : Admissible K M k d Q N a b)
    (hx : X ≡ a [MOD N^3]) (hy : Y ≡ b [MOD N^3]) :
    Content N (Cx M d) (scale M d X) ∧ Content N 1 Y ∧ Content N 1 (u M d X Y) ∧
    Content N (2*M) (K*(Y:ℤ)-scale M d X) ∧ Content N (2*M*Q) (F K (scale M d X) Y) := by
  have ht := h.localData X Y hx hy
  obtain ⟨w,hw,hu⟩ := content_phi h ht
  obtain ⟨hv,hf⟩ := identities (d:=d) (X:=X) (Y:=Y) h.weight
  refine ⟨⟨X,by unfold scale Cx;push_cast;rfl,?_⟩,⟨Y,by simp,?_⟩,
    ⟨u M d X Y,by simp,?_⟩,⟨v k d X Y,by simpa using hv,?_⟩,⟨w,?_,hu⟩⟩
  · intro r hr hd
    rw [Int.natCast_dvd_natCast,← ZMod.natCast_eq_zero_iff]
    exact (ht r hr hd).xunit
  · intro r hr hd
    rw [Int.natCast_dvd_natCast,← ZMod.natCast_eq_zero_iff]
    exact (ht r hr hd).yunit
  · intro r hr hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (ht r hr hd).uunit
  · intro r hr hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (ht r hr hd).vunit
  · unfold F
    rw [hf,hw]
    push_cast
    ring

theorem weight_nz (h : Admissible K M k d Q N a b) : 2*M≠0 ∧ Cx M d≠0 := by
  have hb : 2*M≠0 := (mul_ne_zero_iff.mp
    (h.weight ▸ (show K≠0 by have := h.low;omega) : 2*M*k≠0)).1
  exact ⟨hb,mul_ne_zero hb (pow_ne_zero _ h.d0)⟩

theorem raw_local (h : Admissible K M k d Q N a b) :
    RawLocal K N (Cx M d*N^3) (Cx M d) (2*M) (2*M*Q) (Cx M d*a) b := by
  obtain ⟨hb,ha⟩ := weight_nz h
  have h₂ (r : ℕ) (hr : r.Prime) (hd : r∣2*d) : r∣N :=
    h.support r hr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hB (r : ℕ) (hr : r.Prime) (hd : r∣2*M) : r∣N := by
    apply h.support r hr
    have hh : r∣K := h.weight.symm ▸ dvd_mul_of_dvd_left hd _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh _) _) _) _
  have hA (r : ℕ) (hr : r.Prime) (hd : r∣Cx M d) : r∣N := by
    rcases hr.dvd_mul.mp hd with hd' | hd'
    · exact hB r hr hd'
    exact h₂ r hr (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hd') _)
  refine ⟨h.low,h.four,h.N0,mul_ne_zero ha (pow_ne_zero _ h.N0),ha,hb,
    mul_ne_zero hb h.qfree.ne_zero,?_,?_,?_,?_⟩
  · intro r hr hd
    rcases hr.dvd_mul.mp hd with hd' | hd'
    · exact h₂ r hr (dvd_mul_of_dvd_left hd' _)
    exact h.support r hr (dvd_mul_of_dvd_right hd' _)
  · intro r hr
    refine ⟨fun hd => dvd_mul_of_dvd_right (dvd_trans hd (dvd_pow_self _ (by decide : 3≠0))) _,?_⟩
    intro hd
    exact (hr.dvd_mul.mp hd).elim (hA r hr) hr.dvd_of_dvd_pow
  · intro r hr hd
    rcases hr.dvd_mul.mp hd with hd' | hd'
    · exact (hr.dvd_mul.mp hd').elim (hA r hr) (hB r hr)
    exact (hr.dvd_mul.mp hd').elim (hB r hr)
      (fun hrQ => h.support r hr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrQ _) _))
  intro x y hx hy
  obtain ⟨X,hX⟩ := (hx.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  subst x
  exact full_content h (Nat.ModEq.mul_left_cancel' ha hx) (hy.of_mul_left _)

end ReciprocalSums.Diophantine.Raw
