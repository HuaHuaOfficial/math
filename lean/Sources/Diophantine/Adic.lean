import DotsRectangle

/-! Actual nonempty open sets in the five-form p-adic problem.
    A single pair of integral centres works at every finite place in S. -/
namespace DotsAdic
open DotsRaw DotsRectangle
variable {K N L A B C a b x y p r : ℕ}

abbrev Windows := ∀ (p : ℕ) [Fact p.Prime], Set (ℤ_[p] × ℤ_[p])

noncomputable def pf [Fact p.Prime] (K : ℕ) (x y : ℤ_[p]) : ℤ_[p] :=
  (x-y)*(K*y-x)-16*x*y

def OrderData (K A B C : ℕ) [Fact p.Prime] (x y : ℤ_[p]) : Prop :=
  ‖x‖=‖(A:ℤ_[p])‖ ∧ ‖y‖=1 ∧ ‖x-y‖=1 ∧
  ‖K*y-x‖=‖(B:ℤ_[p])‖ ∧ ‖pf K x y‖=‖(C:ℤ_[p])‖

def tube (K L a b : ℕ) : Windows := fun p _ =>
  {w : ℤ_[p] × ℤ_[p] |
    ‖w.1-a‖ < ‖(p:ℤ_[p])^(L.factorization p)‖ ∧
    ‖w.2-b‖ < ‖(p:ℤ_[p])^(L.factorization p)‖ ∧
    ‖w.1-a‖ < ‖(a:ℤ_[p])‖ ∧ ‖w.2-b‖ < ‖(b:ℤ_[p])‖ ∧
    ‖(w.1-w.2)-((a:ℤ_[p])-b)‖ < ‖(a:ℤ_[p])-b‖ ∧
    ‖(K*w.2-w.1)-((K:ℤ_[p])*b-a)‖ < ‖(K:ℤ_[p])*b-a‖ ∧
    ‖pf K w.1 w.2-pf K (a:ℤ_[p]) b‖ < ‖pf K (a:ℤ_[p]) b‖}

theorem tube_open (K L a b p : ℕ) [Fact p.Prime] : IsOpen (tube K L a b p) := by
  unfold tube pf
  simp only [Set.ofPred_and]
  repeat' first | refine IsOpen.inter ?_ ?_ | apply isOpen_lt <;> fun_prop

section
variable [fp : Fact p.Prime]

theorem abs_unit {z : ℤ} (h : ¬(p:ℤ)∣z) : ‖(z:ℤ_[p])‖=1 := by
  exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt
    (fun hl => h ((PadicInt.norm_int_lt_one_iff_dvd z).mp hl)))

theorem content_norm {z : ℤ} (h : Content N A z) (hd : p∣N) :
    ‖(z:ℤ_[p])‖=‖(A:ℤ_[p])‖ := by
  obtain ⟨w,he,hu⟩ := h
  rw [he,Int.cast_mul,Int.cast_natCast,norm_mul,abs_unit (hu p fp.out hd),mul_one]

theorem norm_stable {x y : ℤ_[p]} (h : ‖x-y‖<‖y‖) : ‖x‖=‖y‖ := by
  have hs : ‖x+ -y‖<‖-y‖ := by simpa [sub_eq_add_neg] using h
  simpa using PadicInt.norm_eq_of_norm_add_lt_right hs

theorem centre_data (h : RawLocal K N L A B C a b) (hd : p∣N) :
    OrderData K A B C (a:ℤ_[p]) b := by
  obtain ⟨hx,hy,hu,hv,hf⟩ := h.data a b (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using content_norm hx hd
  · simpa using content_norm hy hd
  · simpa using content_norm hu hd
  · simpa using content_norm hv hd
  · simpa [pf,F] using content_norm hf hd

theorem tube_centre (h : RawLocal K N L A B C a b) (hd : p∣N) :
    ((a:ℤ_[p]),(b:ℤ_[p]))∈tube K L a b p := by
  obtain ⟨hx,hy,hu,hv,hf⟩ := centre_data h hd
  have hp : 0<‖(p:ℤ_[p])^(L.factorization p)‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr fp.out.ne_zero))
  have ha : 0<‖(A:ℤ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr h.a0)
  have hb : 0<‖(B:ℤ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr h.b0)
  have hc : 0<‖(C:ℤ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr h.c0)
  simp only [tube,Set.mem_ofPred_eq,sub_self,norm_zero,hx,hy,hu,hv,hf]
  exact ⟨hp,hp,ha,zero_lt_one,zero_lt_one,hb,hc⟩

theorem tube_data (h : RawLocal K N L A B C a b) (hd : p∣N)
    {w : ℤ_[p] × ℤ_[p]} (hw : w∈tube K L a b p) : OrderData K A B C w.1 w.2 := by
  obtain ⟨hx,hy,hu,hv,hf⟩ := centre_data h hd
  obtain ⟨-,-,dx,dy,du,dv,df⟩ := hw
  exact ⟨(norm_stable dx).trans hx,(norm_stable dy).trans hy,(norm_stable du).trans hu,
    (norm_stable dv).trans hv,(norm_stable df).trans hf⟩

theorem close_int {e : ℕ} (h : ‖(x:ℤ_[p])-a‖ < ‖(p:ℤ_[p])^e‖) :
    p^e∣((a:ℤ)-x).natAbs := by
  rw [← Int.natCast_dvd,Nat.cast_pow,← PadicInt.norm_int_le_pow_iff_dvd]
  rw [PadicInt.norm_p_pow] at h
  push_cast
  rw [norm_sub_rev]
  exact h.le

end

theorem assemble (hl : L≠0)
    (h : ∀ p : ℕ, p.Prime → p∣L → p^L.factorization p∣((a:ℤ)-x).natAbs) :
    x ≡ a [MOD L] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e=0
  · simp [he]
  have hh := dvd_trans (dvd_pow_self p he) hd
  exact dvd_trans (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hl).mp hd)) (h p hp hh)

theorem integral_pullback (h : RawLocal K N L A B C a b)
    (hw : ∀ p : ℕ, ∀ [Fact p.Prime], p∣N → ((x:ℤ_[p]),(y:ℤ_[p]))∈tube K L a b p) :
    x ≡ a [MOD L] ∧ y ≡ b [MOD L] := by
  constructor
  · apply assemble h.l0
    intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    exact close_int (hw p ((h.primes p hp).mpr hd)).1
  · apply assemble h.l0
    intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    exact close_int (hw p ((h.primes p hp).mpr hd)).2.1


/-- The local sets are chosen before the primes, independently of the
    height. The norm conditions exactly prescribe the five contents. -/
structure LocalWindows (K N A B C : ℕ) (D : Windows) : Prop where
  low : 32≤K
  four : 4∣K
  n0 : N≠0
  a0 : A≠0
  b0 : B≠0
  c0 : C≠0
  cover : ∀ r : ℕ, r.Prime → r∣2*DotsPlan.old K → r∣N
  constants : ∀ r : ℕ, r.Prime → r∣A*B*C → r∣N
  opens : ∀ r : ℕ, ∀ [Fact r.Prime], r∣N →
    IsOpen (D r) ∧ (D r).Nonempty ∧ ∀ w ∈ D r, OrderData K A B C w.1 w.2

theorem windows_of_congruences (h : RawLocal K N L A B C a b) :
    LocalWindows K N A B C (tube K L a b) := by
  refine ⟨h.low,h.four,h.n0,h.a0,h.b0,h.c0,h.cover,h.constants,?_⟩
  intro r hr hd
  exact ⟨tube_open _ _ _ _ _,⟨_,tube_centre h hd⟩,fun _ hw => tube_data h hd hw⟩

/-- Only the existence consequence of the analytic theorem P is requested.
    The modulus 1 in RawPrime carries no extra congruence restriction.
    The contents of y and x−y are 1, as in the actual specialization. -/
def OpenP (K : ℕ) : Prop :=
  ∀ N A B C : ℕ, ∀ D : Windows, LocalWindows K N A B C D →
    ∀ t η : ℚ, Strict K t η →
    ∃ H : ℝ, 0<H ∧ ∃ x Y X U V W : ℕ,
      Inside t η ((x:ℝ)/H) ((Y:ℝ)/H) ∧ RawPrime K N 1 A B C 0 0 x Y X U V W ∧
      ∀ r : ℕ, ∀ [Fact r.Prime], r∣N → ((x:ℤ_[r]),(Y:ℤ_[r]))∈D r

theorem original_of_open (hP : OpenP K) : OriginalP K := by
  intro N L A B C a b h t η ht
  obtain ⟨H,hH,x,Y,X,U,V,W,hwin,s,hw⟩ :=
    hP N A B C _ (windows_of_congruences h) t η ht
  obtain ⟨hx,hy⟩ := integral_pullback h hw
  exact ⟨H,hH,x,Y,X,U,V,W,hwin,hx,hy,s.xp,s.yp,s.up,s.vp,s.wp,s.apart,s.outside,
    s.xeq,s.ueq,s.veq,s.feq⟩

theorem scaled_of_open (hP : OpenP K) : DotsScaled.PrimeSelectionScaled K :=
  narrow (original_of_open hP)

theorem prime_input_of_open (hP : ∀ K : ℕ, 32≤K → 4∣K → OpenP K) :
    DotsTerminal.AllPrimeSelections :=
  fun K hk h4 => scaled_of_open (hP K hk h4)

theorem threshold_of_open (hP : ∀ K : ℕ, 32≤K → 4∣K → OpenP K)
    (ht : DotsTerminal.EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  DotsTerminal.threshold_of_inputs (prime_input_of_open hP) ht

end DotsAdic
#print axioms DotsAdic.tube_open
#print axioms DotsAdic.tube_centre
#print axioms DotsAdic.tube_data
#print axioms DotsAdic.integral_pullback
#print axioms DotsAdic.windows_of_congruences
#print axioms DotsAdic.original_of_open
#print axioms DotsAdic.scaled_of_open
#print axioms DotsAdic.threshold_of_open
