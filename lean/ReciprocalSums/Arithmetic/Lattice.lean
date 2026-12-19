import ReciprocalSums.Arithmetic.Transference
import ReciprocalSums.Arithmetic.LocalDensity

/-! Specialization of the exact finite-field counts to the normalized
integral quotients on the actual search box. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace ReciprocalSums.Lattice
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.FiveTerm ReciprocalSums.Count ReciprocalSums.Collision
open ReciprocalSums.Transference G5.RootBonferroni
variable {K N L A B C a b x y p : ℕ} {t η : ℚ} {H : ℝ}

theorem quotient_exact {z : ℤ} (h : Content N C z) (hz : 0≤z) :
    z=(C:ℤ)*((z.toNat/C:ℕ):ℤ) := by
  have hd : C∣z.toNat := by
    rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hz]
    obtain ⟨w,hw,-⟩ := h
    exact ⟨w,hw⟩
  rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,Int.toNat_of_nonneg hz]

theorem box_positive (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H) :
    0 < y ∧ y < x ∧ x < K*y ∧ 0 < F K x y := by
  have hi := ((mem_box hh).mp hz).2.2
  obtain ⟨hy,hu,hv,hf⟩ := hr.2 _ _ hi
  have hy' : 0 < (y:ℝ) := by simpa using (lt_div_iff₀ hh).mp hy
  have hu' : (y:ℝ)<x := (div_lt_div_iff_of_pos_right hh).mp hu
  have hv' : (x:ℝ)<(K:ℝ)*y := by
    rw [← mul_div_assoc] at hv
    exact (div_lt_div_iff_of_pos_right hh).mp hv
  have hf' : 0 < (F K x y:ℝ) := by
    unfold RF at hf
    field_simp at hf
    unfold F
    push_cast
    linarith
  exact ⟨by exact_mod_cast hy',by exact_mod_cast hu',by exact_mod_cast hv',by exact_mod_cast hf'⟩

theorem content_of_box (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H) :
    (x:ℤ) = (A:ℤ)*(linearQ K A B (x,y) 0:ℤ) ∧
    (x:ℤ)-y = (linearQ K A B (x,y) 2:ℤ) ∧
    (K:ℤ)*y-x = (B:ℤ)*(linearQ K A B (x,y) 3:ℤ) ∧
    F K x y = (C:ℤ)*(normQ K C (x,y):ℤ) := by
  obtain ⟨hx,hy,-⟩ := (mem_box hh).mp hz
  obtain ⟨hX,-,hU,hV,hW⟩ := h.data x y hx hy
  obtain ⟨-,hu,hv,hf⟩ := box_positive hr hh hz
  refine ⟨?_,?_,?_,quotient_exact hW hf.le⟩
  · change (x:ℤ) = (A:ℤ)*((x/A:ℕ):ℤ)
    simpa only [Int.toNat_natCast] using quotient_exact hX (by positivity)
  · exact (Int.toNat_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.le : (y:ℤ)≤x))).symm
  · exact quotient_exact hV (sub_nonneg.mpr (by exact_mod_cast hv.le))

theorem old_unit (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H)
    (hp : p.Prime) (hd : p∣N) :
    ¬ bad (linearQ K A B (x,y)) p ∧ ¬p∣normQ K C (x,y) := by
  obtain ⟨hx,hy,-⟩ := (mem_box hh).mp hz
  obtain ⟨hX,hY,hU,hV,hW⟩ := h.data x y hx hy
  obtain ⟨eX,eU,eV,eW⟩ := content_of_box h hr hh hz
  have h₀ := ReciprocalSums.Diophantine.Parity.coprime_free hp (content_coprime hX h.a0 eX) hd
  have h₁ := ReciprocalSums.Diophantine.Parity.coprime_free hp
    (content_coprime (w:=y) hY one_ne_zero (by simp)) hd
  have h₂ := ReciprocalSums.Diophantine.Parity.coprime_free hp
    (content_coprime (w:=linearQ K A B (x,y) 2) hU one_ne_zero (by simpa using eU)) hd
  have h₃ := ReciprocalSums.Diophantine.Parity.coprime_free hp (content_coprime hV h.b0 eV) hd
  refine ⟨?_,ReciprocalSums.Diophantine.Parity.coprime_free hp (content_coprime hW h.c0 eW) hd⟩
  rintro ⟨i,hi⟩
  fin_cases i
  · exact h₀ hi
  · exact h₁ hi
  · exact h₂ hi
  · exact h₃ hi

theorem unramified (h : RawLocal K N L A B C a b)
    (hp : p.Prime) (hd : ¬p∣N) :
    ¬(p:ℤ)∣2*(K:ℤ)*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K := by
  have hk := h.low
  have hn : ¬p∣2*(K*(K-1)*uniformDelta K) := by
    intro h'
    apply hd
    apply h.cover p hp
    unfold old
    rcases hp.dvd_mul.mp h' with h'|h'
    · exact dvd_mul_of_dvd_left h' _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h' _) _
  intro he
  apply hn
  rw [← Int.natCast_dvd_natCast]
  unfold uniformDelta
  unfold ReciprocalSums.Arithmetic.Local.discZ at he
  have h₁ : 1≤K := by omega
  have h₉ : 9≤K := by omega
  have h₂₅ : 25≤K := by omega
  push_cast [Nat.cast_sub h₁,Nat.cast_sub h₉,Nat.cast_sub h₂₅]
  simpa only [mul_assoc] using he

theorem local_densities (h : RawLocal K N L A B C a b)
    [hp : Fact p.Prime] (hd : ¬p∣N) (s : Finset (Fin 4)) :
    ((ReciprocalSums.Arithmetic.Local.lineBad (K:ZMod p) s).card : ℝ) / (ReciprocalSums.Arithmetic.Local.normUnit (K:ZMod p)).card =
      (s.card:ℝ) / ((p:ℝ) - (legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ)) ∧
    ((ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) s).card : ℝ) =
      1 + ((s.card:ℝ) + 1 + (legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ))*((p:ℝ)-1) := by
  simpa only [Int.cast_natCast] using
    ReciprocalSums.Arithmetic.Local.prime_local_densities p K (unramified h hp.out hd) s

def red (p : ℕ) (z : ℕ × ℕ) : ZMod p × ZMod p := (z.1,z.2)

theorem reduced_quotients (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H)
    [hp : Fact p.Prime] (hd : ¬p∣N) :
    (p∣normQ K C (x,y) ↔ ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) (red p (x,y)) = 0) ∧
    ∀ i : Fin 4, p∣linearQ K A B (x,y) i ↔
      ReciprocalSums.Arithmetic.Local.L (K:ZMod p) i (red p (x,y)) = 0 := by
  have ha : (A:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun e =>
    hd (h.constants p hp.out (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)))
  have hb : (B:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun e =>
    hd (h.constants p hp.out (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)))
  have hc : (C:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun e =>
    hd (h.constants p hp.out (dvd_mul_of_dvd_right e _)))
  obtain ⟨eX,eU,eV,eW⟩ := content_of_box h hr hh hz
  have ex := congrArg (fun a : ℤ => (a:ZMod p)) eX
  have eu := congrArg (fun a : ℤ => (a:ZMod p)) eU
  have ev := congrArg (fun a : ℤ => (a:ZMod p)) eV
  have ew := congrArg (fun a : ℤ => (a:ZMod p)) eW
  unfold F at ew
  push_cast at ex eu ev ew
  constructor
  · have hq : ReciprocalSums.Arithmetic.Local.Q (K:ZMod p) (red p (x,y)) =
        (C:ZMod p)*normQ K C (x,y) := by
      unfold ReciprocalSums.Arithmetic.Local.Q red
      dsimp only
      linear_combination ew
    rw [hq,mul_eq_zero,or_iff_right hc,ZMod.natCast_eq_zero_iff]
  intro i
  rw [← ZMod.natCast_eq_zero_iff]
  fin_cases i
  · change (linearQ K A B (x,y) 0:ZMod p)=0 ↔ (x:ZMod p)=0
    rw [ex,mul_eq_zero,or_iff_right ha]
  · rfl
  · change (linearQ K A B (x,y) 2:ZMod p)=0 ↔ (x:ZMod p)-y=0
    rw [eu]
  · change (linearQ K A B (x,y) 3:ZMod p)=0 ↔ (K:ZMod p)*y-x=0
    rw [ev,mul_eq_zero,or_iff_right hb]

theorem local_events (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H)
    [hp : Fact p.Prime] (hd : ¬p∣N) (s : Finset (Fin 4)) :
    (red p (x,y) ∈ ReciprocalSums.Arithmetic.Local.lineBad (K:ZMod p) s ↔
      ¬p∣normQ K C (x,y) ∧ ∃ i ∈ s, p∣linearQ K A B (x,y) i) ∧
    (red p (x,y) ∈ ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p) s ↔
      p∣normQ K C (x,y) ∨ ∃ i ∈ s, p∣linearQ K A B (x,y) i) := by
  obtain ⟨hq,hl⟩ := reduced_quotients h hr hh hz hd
  simp only [ReciprocalSums.Arithmetic.Local.lineBad,ReciprocalSums.Arithmetic.Local.semiBad,Finset.mem_filter,Finset.mem_univ,
    true_and,hq,hl,ne_eq,iff_self,and_self]

end ReciprocalSums.Lattice
end
