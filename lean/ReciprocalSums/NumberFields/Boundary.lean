import ReciprocalSums.NumberFields.VdC
import ReciprocalSums.NumberFields.Height
import ReciprocalSums.Arithmetic.LogScale
open scoped Classical BigOperators ComplexConjugate
open Finset Filter ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields.VdC
set_option autoImplicit false
variable {X J m b r D A : ℕ} {f : ℤ → ℂ} {g : ℤ → Prop}

def fee (M B : ℝ) (r : ℕ) := M^r * (2*B^2+2*M) + 4*M

theorem fee_bound {N T M B Y J X : ℝ} (hN0 : 0≤N) (hX : 0<X) (hY : 1≤Y)
    (hM : 0≤M) (hN : N≤M*X) (hT0 : 0≤T)
    (hJ : X/Y/2 ≤ J) (hJ' : J ≤ X/Y)
    (hT : T ≤ X^(r+3)/Y^3) :
    (N^r * (2*B^2*J^2 + 2*N*(X/Y)) + 2*N/(J*(X/Y))*T) / X^(r+2) ≤
      fee M B r / Y := by
  have hY' : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hJ₀ : 0<J := lt_of_lt_of_le (by positivity) hJ
  have hJJ : J^2 ≤ X^2/Y := by
    apply (pow_le_pow_left₀ hJ₀.le hJ' 2).trans
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hY' (le_self_pow₀ hY (by decide))
  calc
    _ ≤ ((M*X)^r * (2*B^2*(X^2/Y) + 2*(M*X)*(X/Y)) +
        2*(M*X)/(X/Y/2*(X/Y))*(X^(r+3)/Y^3)) / X^(r+2) := by gcongr
    _ = _ := by
      rw [mul_pow,pow_add X r 3,pow_add X r 2]
      unfold fee
      field_simp
      ring


theorem eventual_transfer (hD : 1 ≤ D) (hm : 0 < m) (b r A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ℤ → ℂ, OneBound f →
    profileMoment D X (r+1) f ≤ 1/(Real.log X)^(3*(A+1)) →
    ∀ g, Boundary m b g → profileMoment D X r (restrict g f) ≤ 1/(Real.log X)^A := by
  let M := 8*(D:ℝ)+1
  let B := (2:ℝ)^r*b
  filter_upwards [eventually_ge_atTop 1, ReciprocalSums.MeanValues.Lattice.log_eventually 1, ReciprocalSums.MeanValues.Lattice.log_eventually (m:ℝ),
    ReciprocalSums.MeanValues.Lattice.log_eventually (fee M B r), log_power_small 2 (A+1)] with X hx hlog hm' hfee h2
  intro f hf hprof g hg
  let T := 2*D*X
  let U := Real.log X
  let Y := U^(A+1)
  let W := (X:ℝ)/Y
  let J := ⌊W⌋₊
  have hY : 1 ≤ Y := one_le_pow₀ hlog
  have hU : 0 < U := zero_lt_one.trans_le hlog
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hW : 2 ≤ W := (le_div_iff₀ hY').mpr h2
  have hW' : 0 < W := by linarith
  have hJ : (J:ℝ) ≤ W := Nat.floor_le hW'.le
  have hJ' : W/2 ≤ (J:ℝ) := by
    have hj : W < (J:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hp : 0 < J := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hJ')
  have hmY : (m:ℝ) ≤ Y := hm'.trans (le_self_pow₀ hlog (by omega))
  have hmt : m*J ≤ T := by
    have hmx : m*J ≤ X := by
      have he : (m:ℝ)*J ≤ (X:ℝ) := calc
        _ ≤ Y*W := by gcongr
        _ = _ := by unfold W; field_simp
      exact_mod_cast he
    exact hmx.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsize : 4*(T:ℝ)+1 ≤ M*X := by
    unfold T M
    push_cast
    linarith
  have hc : clip T (restrict g f) = restrict g (clip T f) := by
    funext n
    by_cases h : g n <;> simp [clip,restrict,h]
  have hb : OneBound (clip T f) := by
    intro x
    by_cases h : x.natAbs ≤ T <;> simp [clip,h,hf x]
  have hfoo : integerMoment T (r+1) (clip T f) ≤ (X:ℝ)^(r+3)/Y^3 := by
    unfold profileMoment at hprof
    rw [Nat.mul_comm 3 (A+1),pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hprof
    exact (le_div_iff₀ (by positivity)).mpr hprof
  have hB := moment_bound (clip_confined T f) hb hg hmt hp hm hW' r
  unfold profileMoment
  rw [hc]
  refine (div_le_div_of_nonneg_right hB (by positivity)).trans ?_
  apply (fee_bound (B:=B) (by positivity) (by positivity) hY (by unfold M; positivity)
    hsize (integerMoment_nonneg _ _ _) hJ' hJ hfoo).trans
  rw [div_le_div_iff₀ hY' (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hfee (by positivity : 0 ≤ U^A)).trans
    (le_of_eq (pow_succ' U A).symm)

end ReciprocalSums.PrimesInNumberFields.VdC
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter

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

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p : ℤ → Prop} {j : ℕ}

/-- A single progression inside one arbitrary bounded convex real window
    has two translated endpoint losses, without partitioning the physical scale. -/
theorem boundary_of_between (hp : ∀ x, p x → x ∈ ReciprocalSums.MeanValues.short X)
    (hc : ∀ l y z : ℤ, l ≤ y → y ≤ z → p l → p z →
      ((M:ℤ) ∣ y-l ∨ (M:ℤ) ∣ z-y) → p y) :
    VdC.Boundary M (2*M) p := by
  intro j
  let F := (ReciprocalSums.MeanValues.short X).filter p
  have he (x : ℤ) : x ∈ F ↔ p x :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hp x h,h⟩⟩
  by_cases hF : F.Nonempty
  · let l := F.min' hF
    let z := F.max' hF
    have hl : p l := (he _).mp (min'_mem _ _)
    have hz : p z := (he _).mp (max'_mem _ _)
    let v := ((M*j:ℕ):ℤ)
    have hv : 0 ≤ v := by positivity
    have hv' : (M:ℤ) ∣ v := by unfold v; exact_mod_cast dvd_mul_right M j
    refine ⟨Ico l (l+v) ∪ Ioc z (z+v),?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [Int.card_Ico,Int.card_Ioc,add_sub_cancel_left,add_sub_cancel_left,
        mul_assoc,two_mul]
      exact le_rfl
    intro x hx
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hx)
    rw [mem_Ico] at ha
    rw [mem_Ioc] at hb
    change p x ↔ p (x-v)
    have div : (M:ℤ) ∣ x-(x-v) := by rwa [sub_sub_cancel]
    constructor
    · intro hx'
      have hmin : l ≤ x := min'_le F _ ((he _).mpr hx')
      exact hc l (x-v) x (by omega) (by omega) hl hx' (Or.inr div)
    · intro hx'
      have hmax : x-v ≤ z := le_max' F _ ((he _).mpr hx')
      exact hc (x-v) x z (by omega) (by omega) hx' hz (Or.inl div)
  · have he' (x : ℤ) : ¬p x := fun h => hF ⟨x,(he _).mpr h⟩
    exact ⟨∅,Nat.zero_le _,fun x _ => by simp [he']⟩

def axis (d : Fin 4 → ℕ) (A L C a b X : ℕ) (t η : ℚ) (H : ℝ)
    (i : Fin 4) (k : ℤ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ d i*n ≤ X ∧ k = (n:ℤ) ∧ coordGate A L C a b t η H i n

theorem axis_small {i : Fin 4} (hd : 0 < d i) (k : ℤ)
    (hk : axis d A L C a b X t η H i k) : 1 ≤ k ∧ k ≤ X := by
  obtain ⟨n,hn,hn',rfl,-⟩ := hk
  have hnx := (Nat.le_mul_of_pos_left _ hd).trans hn'
  omega

theorem abs_between {x y z a r : ℝ} (h : x ≤ y) (h' : y ≤ z)
    (hx : |x-a| ≤ r) (hz : |z-a| ≤ r) : |y-a| ≤ r :=
  abs_le.mpr ⟨(abs_le.mp hx).1.trans (sub_le_sub_right h _),
    (sub_le_sub_right h' _).trans (abs_le.mp hz).2⟩

theorem boundary_axis {i : Fin 4} (hd : 0 < d i) (hh : 0 < H) :
    VdC.Boundary (L*C) (2*(L*C)) (axis d A L C a b X t η H i) := by
  apply boundary_of_between (X:=X)
  · intro k hk
    obtain ⟨hx,hy⟩ := axis_small hd _ hk
    exact mem_Icc.mpr ⟨by omega,hy⟩
  intro l s z hs hs' hl hz hm
  obtain ⟨x,hx,-,rfl,hxg⟩ := hl
  obtain ⟨y,-,hy,rfl,hyg⟩ := hz
  have hs₀ : ((s.toNat:ℕ):ℤ) = s := by omega
  have hx' : x ≤ s.toNat := by omega
  have hy' : s.toNat ≤ y := by omega
  have hc : s.toNat ≡ x [MOD L*C] ∨ s.toNat ≡ y [MOD L*C] := by
    rcases hm with hm | hm
    · left
      symm
      rwa [Nat.modEq_iff_dvd, hs₀]
    · right
      rwa [Nat.modEq_iff_dvd, hs₀]
  refine ⟨s.toNat,by omega,(Nat.mul_le_mul_left _ hy').trans hy,hs₀.symm,?_,?_⟩
  · intro hi
    obtain ⟨hxa,hxt⟩ := hxg.1 hi
    obtain ⟨hya,hyt⟩ := hyg.1 hi
    refine ⟨hc.elim (fun h => (h.mul_left _).trans hxa) (fun h => (h.mul_left _).trans hya),
      abs_between ?_ ?_ hxt hyt⟩ <;> gcongr
  · intro hi
    obtain ⟨hxa,hxt⟩ := hxg.2 hi
    obtain ⟨hya,hyt⟩ := hyg.2 hi
    refine ⟨hc.elim (fun h => h.trans hxa) (fun h => h.trans hya),
      abs_between ?_ ?_ hxt hyt⟩ <;> gcongr

theorem moment_dilate {f : ℤ → ℂ} (hf : confined X f) (hd : 0 < n)
    (hF : confined X (dilate n f)) (j : ℕ) :
    integerMoment X j (dilate n f) = integerMoment X j f := by
  let p := 6*n*X+1
  have hp : 6*n*X < p := Nat.lt_succ_self _
  have hp' : 6*1*X < p := lt_of_le_of_lt (Nat.mul_le_mul_right X
    (Nat.mul_le_mul_left 6 hd)) hp
  have hp0 : 0 < p := by omega
  let _ : NeZero p := ⟨hp0.ne'⟩
  have ha := hF.cycle_moment Nat.one_pos hp' j
  have hid : dilate 1 (dilate n f) = dilate n f := by
    funext y
    simp [dilate]
  rw [hid,hf.cycle_moment hd hp j] at ha
  exact (div_left_inj₀ (by positivity : (p:ℝ)^(j+2) ≠ 0)).mp ha.symm

end ReciprocalSums.PrimesInNumberFields
