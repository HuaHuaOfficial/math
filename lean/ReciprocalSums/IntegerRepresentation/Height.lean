import ReciprocalSums.IntegerRepresentation.Separate

/-! From the original existence-only mass statement we can escape
any finite list of curve parameters, at the same target N and same
real support. Only a power of a prime already dividing the modulus
is used. In particular, no strengthening to an asymptotic is required. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.IntegerRepresentation
open ReciprocalSums.Diophantine.Rectangle ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Scaled ReciprocalSums.Count

lemma lift_coordinate {K N L A B C a b : ℕ} (h : RawLocal K N L A B C a b)
    (M : ℕ) : ∃ L' b' : ℕ, L∣L' ∧ b' ≡ b [MOD L] ∧ M < b' ∧ b'<L' ∧
      RawLocal K N L' A B C a b' := by
  let b' := b+L*(M+1)
  let L' := L*2^b'
  have hl : 0 < L := Nat.pos_of_ne_zero h.l0
  have hd : L ∣ L' := dvd_mul_right _ _
  have hb : b' ≡ b [MOD L] := by simp [b',Nat.ModEq]
  have ht : b' < L' := lt_of_lt_of_le (show b'<2^b' from Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ hl)
  have hw : M<b' := by
    have := Nat.le_mul_of_pos_left (M+1) hl
    unfold b'
    omega
  refine ⟨L',b',hd,hb,hw,ht,h.low,h.four,h.n0,(Nat.lt_of_le_of_lt (Nat.zero_le _) ht).ne',
    h.a0,h.b0,h.c0,h.cover,?_,h.constants,?_⟩
  · intro r hr
    constructor
    · intro hrN
      exact dvd_trans ((h.primes r hr).mp hrN) hd
    · intro hrL
      rcases hr.dvd_mul.mp hrL with ha|ha
      · exact (h.primes r hr).mpr ha
      · exact h.cover r hr (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow ha) _)
  · intro x y hx hy
    exact h.data x y (hx.of_dvd hd) ((hy.of_dvd hd).trans hb)

namespace Window
variable {N : ℕ} (w : Window N)

theorem large_den (hp : PositiveMass (K₀ N)) (M : ℕ) :
    ∃ z, w.RibbonPoint z ∧ M < z.2 ∧ M < (w.mu z).den := by
  obtain ⟨L,b,hd,hb,hm,hl,hr⟩ := lift_coordinate w.raw M
  obtain ⟨H,hH,hmass⟩ := hp _ _ _ _ _ _ _ hr _ _ (fixed_strict w.plan.low)
  unfold mass at hmass
  obtain ⟨z,hz,hw⟩ := G5.RootSieveAssembly.exists_positive_term _ _ hmass
  obtain ⟨hx,hy,hi⟩ := (mem_box hH).mp hz
  have h₀ : z ∈ w.broadSupport H :=
    (mem_box hH).mpr ⟨hx.of_dvd hd,(hy.of_dvd hd).trans hb,hi⟩
  have h₁ := w.from_support hH h₀ hw
  have h₂ : M < z.2 := lt_of_lt_of_le hm (by
    have he : z.2 % L = b := by simpa only [Nat.mod_eq_of_lt hl] using
      (show z.2 % L = b % L from hy)
    exact he ▸ Nat.mod_le z.2 L)
  obtain ⟨U,V,_,hv,_,he,_,_,hu⟩ := w.ribbon_factor h₁
  refine ⟨z,h₁,h₂,?_⟩
  rw [he]
  exact lt_of_lt_of_le (by omega : M < U) (Nat.le_mul_of_pos_right _ hv.pos)

theorem escape_list (hp : PositiveMass (K₀ N)) (E : Finset ℚ) :
    ∃ z, w.RibbonPoint z ∧ w.mu z ∉ E := by
  obtain ⟨z,hz,-,he⟩ := w.large_den hp (E.sup Rat.den)
  exact ⟨z,hz,fun h => he.not_ge (Finset.le_sup (f:=Rat.den) h)⟩

end Window

def CofiniteInput (P : ℚ → Prop) : Prop :=
  ∀ (N : ℕ) (hN : 3≤N), ∃ E : Finset ℚ, ∀ z,
    (chosen N hN).RibbonPoint z → (chosen N hN).mu z ∉ E →
      P ((chosen N hN).mu z)

theorem broad_of_cofinite (hp : ∀ K : ℕ, 32≤K → 4∣K → PositiveMass K)
    {P : ℚ → Prop} (h : CofiniteInput P) : BroadJoint P := by
  intro N hN
  let w := chosen N hN
  obtain ⟨E,hE⟩ := h N hN
  obtain ⟨z,hz,he⟩ := w.escape_list (hp _ w.plan.low w.plan.four) E
  exact ⟨z,hz,hE z hz he⟩

theorem full_of_cofinite (hp : ∀ K : ℕ, 32≤K → 4∣K → PositiveMass K)
    {B : ℕ} (h : CofiniteInput (RealTestAt B)) : Full :=
  full_of_broad_test (broad_of_cofinite hp h)

end ReciprocalSums.IntegerRepresentation
