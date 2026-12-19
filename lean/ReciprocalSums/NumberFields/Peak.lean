import ReciprocalSums.NumberFields.Shift
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre
local instance peakFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {Z n : ℕ}

/-! Application to the genuine smaller-prime semiprime tail. The slope of the
    local change of variables may contain arbitrary fixed denominators.
    No power saving is assumed for a semiprime or prime-element sum. -/

theorem avoids_small (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (hK : K = 4*(n+5)) (hZ : 1 < Z) (hZL : K*(A+B+K+1) ≤ Z)
    (hz : Z^2 < z) (hc : c ≠ 0)
    (hchart : Chart K L A B C a b t η H e c S r d)
    (hfour : FourControl e c S r (fine d g (Z^stretch)) v D (Z^stretch) q P)
    {I : Ideal (𝓞 E)} (hi : I ∈ smaller (𝓞 E) M z)
    (α : 𝓞 E) (hα : α ∈ S)
    (hhot : block e r (fine d g (Z^stretch)) α ≠ 0)
    (he : eligible c I α)
    (p : ℕ) (hp : p ∈ primeSet e n (oldSet N A r d) Z) :
    ¬G5.RootTransportMoment.bad (4*(n+5)) (fun _ => univ) (thetaPerm A r d) p
      (coord e α) := by
  obtain ⟨hI,hiZ,-⟩ := mem_window.mp hi
  obtain ⟨J,hJ,hij,hgen⟩ := he
  obtain ⟨hset,hnot⟩ := mem_sdiff.mp hp
  obtain ⟨hpZ,-⟩ := mem_goodPrimes.mp hset
  have ho : p ∉ oldSet N A r d := fun h => hnot (mem_union_left _ h)
  have hN : ¬p∣N := by
    intro h
    exact ho (Finset.mem_range.mpr (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hl.n0) h; omega))
  obtain ⟨hbox,hn,hr⟩ := hchart.pos_eq hl (I*J,α) hα hgen
  have hx : Z^stretch ≤ normQ K C (pos e r d A (I*J,α)) :=
    (hfour.largeIdeal hc _ hα _ hgen).trans hn.ge
  have hlin (i : Fin 4) : (linearQ K A B (pos e r d A (I*J,α)) i).Prime := by
    rw [← hr]
    by_contra h
    apply hhot
    unfold block
    rw [prod_eq_zero (mem_univ i),Complex.ofReal_zero]
    unfold valAt at h
    simp only [fine,atom,theta,ite_eq_right h,zero_div,ite_self]
  rintro ⟨hp',hbad⟩
  have : Fact p.Prime := ⟨hp'⟩
  have hpi := (Nat.pow_le_pow_left hpZ 2).trans_lt (hz.trans_le hiZ)
  have hfree : ¬p∣normQ K C (pos e r d A (I*J,α)) := by
    rw [hn]
    change ¬p ∣ Ideal.absNorm (I*J)
    rw [map_mul]
    exact fun hh => (hp'.dvd_mul.mp hh).elim
      (fresh_norm hE hI hp' hpi) (fresh_norm hE hJ hp' (hpi.trans_le hij))
  have h1 := (mem_localSet _ _ _ _ _).mp hbad
  rw [perm_reads (r:=r) ⟨p,hp'⟩ (I*J,α) hchart hl hα hgen ho
    (hfour.sep 0 1 (by decide))] at h1
  have hkul : ((4*(n+5) : ℤ) : ZMod p) = (K : ZMod p) := by
    rw [hK]
    push_cast
    rfl
  rw [hkul] at h1
  obtain ⟨i,-,hd⟩ := ((ReciprocalSums.Lattice.local_events hl ht hchart.Hpos hbox hN univ).2.mp
    h1).resolve_left hfree
  exact (hpZ.trans_lt (large_quotient hl ht hchart.Hpos hbox hZ hZL hx i)).ne
    (((Nat.dvd_prime (hlin i)).mp hd).resolve_left hp'.ne_one)

theorem theta_size (hX : 1 < X) (n : ℕ) (hn : n ≤ X^2) :
    0 ≤ theta n ∧ theta n ≤ 2*Real.log X := by
  unfold theta
  split
  next hp =>
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp.one_le
    have h2 : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast hn
    refine ⟨Real.log_nonneg h1,?_⟩
    have hh := Real.log_le_log (by linarith : (0:ℝ)<n) h2
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    exact hh
  next =>
    exact ⟨le_rfl,mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hX.le))⟩

theorem fine_size (hX : 1 < X) (hD : 2*D ≤ X)
    (hfour : FourControl e c S r (fine d g X) v D X q P)
    (α : 𝓞 E) (hα : α ∈ S) :
    ‖block e r (fine d g X) α‖ ≤ (2/Real.log X)^4 := by
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  rw [block,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin 4, 2/Real.log X := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      have hsz := (dot_size (r i) (coord e α)).trans
        (Nat.mul_le_mul ((Nat.mul_le_mul_left _ (hfour.heightRow i)).trans hD) (hfour.heightS _ hα))
      have hn : (entries e r α i).toNat / d i ≤ X^2 := by
        rw [sq]
        apply (Nat.div_le_self _ _).trans
        unfold entries
        omega
      obtain ⟨h0,h2⟩ := theta_size hX _ hn
      unfold fine atom scale
      split
      · rw [abs_of_nonneg (by positivity)]
        field_simp
        simpa only [mul_comm _ (2:ℝ)] using h2
      · rw [abs_zero]
        positivity
    _ = _ := by simp [div_pow]


theorem peak_identity (C : ℝ) (x : ℝ) (w : ℝ) (z : ℝ)
    (hw : 0 < w) (hz : 0 < z) :
    C * (2/(w*z))^4 * x^2 / z^(4+1) =
    (16*C*w^5) * x^2 / (w*z)^9 := by
  field_simp
  ring

theorem actual_cap (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (d : Fin 4 → ℕ) :
    ∃ C₁ Z₀ : ℝ, 0<C₁ ∧ 2≤Z₀ ∧
      ∀ Z : ℕ, Z₀≤Z → K*(A+B+K+1) ≤ Z →
      ∀ (H : ℝ) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E)) (g : Fin 4 → ℤ → Prop)
        (v : Fin 4 → ℤ → ℝ) (D q P : ℕ),
      2*D ≤ Z^stretch → 8 ≤ q → c≠0 →
      Chart K L A B C a b t η H e c S r d →
      FourControl e c S r (fine d g (Z^stretch)) v D (Z^stretch) q P →
        FibreCap e S c r d g (Z^stretch) q C₁ := by
  obtain ⟨n,hn,hK⟩ : ∃ n : ℕ, 3≤n ∧ K=4*(n+5) := by
    obtain ⟨m,hm⟩ := hl.four
    have := hl.low
    exact ⟨m-5,by omega,by omega⟩
  obtain ⟨G,W,hG,hW,hb⟩ := G5.RootSemiPeak.original_upper e n hn (oldSet N A r d)
  have hst : 0 < stretch := by have := stretch_ge; omega
  refine ⟨16*G*(stretch:ℝ)^5,W,by positivity,hW,?_⟩
  intro Z hZ hZL H c S g v D q P hD hq hc hchart hfour z hz hzx hpow
  have hZ' : 1 < Z := by exact_mod_cast
    (show (1:ℝ)<Z by linarith)
  have hX := hZ'.trans_le (Nat.le_self_pow hst.ne' _)
  have hlz : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ')
  have him := hb (Z^stretch) Z (normCut e (Z^stretch)) z le_rfl hZ le_rfl
    4 le_rfl (fun _ => univ) (by intros; simp) (thetaPerm A r d) S
    hfour.heightS c hc (block e r (fine d g (Z^stretch))) ((2/Real.log (Z^stretch:ℕ))^4)
    (by positivity) (fun α hα => by
      simpa [G5.RootBoxSieve.normalizing] using fine_size hX hD hfour α hα)
    (fun _ hi => avoids_small hE hl ht hK hZ' hZL (gap_to_minor hZ' hq hpow)
      hc hchart hfour hi)
  refine him.trans (le_of_eq ?_)
  rw [Nat.cast_pow,Real.log_pow]
  exact peak_identity _ _ _ _ (by positivity) hlz

end ReciprocalSums.PrimesInNumberFields
