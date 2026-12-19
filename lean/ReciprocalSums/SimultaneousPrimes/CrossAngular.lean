import ReciprocalSums.HeckeAnalysis.KFinal

/-! The angular Kai estimate in an arbitrary real quadratic. The shape
is independent of the order used to control the finite generator set.
All cells are sums over the SAME finite set of genuine prime ideal pairs. -/
open scoped Classical NumberField ComplexConjugate
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice Finset Filter MeasureTheory ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.PrimesInNumberFields
noncomputable section
namespace ReciprocalSums.CrossSector
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)} {β : 𝓞 E} {c : Ideal (𝓞 E)}
variable {σ τ : E →+* ℂ} {s t P₀ : ℝ} {u₀ : (𝓞 E)ˣ}
variable {X m : ℕ} {W : Set RP} {U Ω : Finset (GenPair E)}

def back2 (s t : ℝ) (z : RP) : RP :=
  ((s*z.2-t*z.1)/(s-t),(z.1-z.2)/(s-t))

theorem back_pair (hn : s ≠ t)
    (hσ : ∀ α, σ (incl E α) = (arch e β s α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β t α:ℂ)) (α : 𝓞 E) :
    back2 s t (points σ τ α) = chartReal e β α := by
  have hp := sub_ne_zero.mpr hn
  have he : points σ τ α = (arch e β s α, arch e β t α) := by simp [points,hσ,hτ]
  rw [he]
  ext <;> unfold back2 arch <;> dsimp only <;> field_simp <;> ring

theorem finite_frame {P : ℝ} (hn : s ≠ t) (hX : 0 < X)
    (ho : 0 < orient e β) (hc : c ≠ 0)
    (hσ : ∀ α, σ (incl E α) = (arch e β s α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β t α:ℂ)) :
    (zframe σ τ c P X).Finite := by
  let f (z : RP) := back2 s t ((X:ℝ) • undial P z)
  have hf : Continuous f := by
    have hb : Continuous (back2 s t) := by unfold back2; fun_prop
    apply hb.comp
    have he : Continuous (undial P) := by unfold undial; fun_prop
    exact he.const_smul (X:ℝ)
  have hu : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hc'⟩ := hu.exists_bound_of_continuousOn
    (f:=fun z => f z - (0,1)) (hf.sub continuous_const).continuousOn
  obtain ⟨n,hnc⟩ := exists_nat_gt C
  apply (finite_pairs ho hc zero_lt_one 0 (n:ℚ)).subset
  intro z hz
  obtain ⟨w,hw,he⟩ := hz.2.2
  have hh := (hc' _ (mem_tile hw)).trans hnc.le
  rw [show f w = chartReal e β z.2 by
    unfold f;rw [he,undo_pts hX,back_pair hn hσ hτ]] at hh
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  refine ⟨hz.1,hz.2.1,?_⟩
  simpa only [Window,Inside,Rat.cast_natCast,Rat.cast_zero,div_one,chartReal,
    Prod.fst_sub,Prod.snd_sub] using hh

def whole (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) (W : Set RP) (X : ℕ) :
    Set (GenPair E) := {z | Prime z.1 ∧ gen z.2 = c*z.1 ∧ pts σ τ X z.2 ∈ W}

def Slim (W : Set RP) : Prop :=
  ∀ P : ℝ, 0 < P → Fits P W →
    ∃ L : ℝ, Tight (planeWeight P) (undial P ⁻¹' W) L

theorem true_window (hP : 0 < P₀) (hf : Fits P₀ W)
    (hz : ∀ z, z∈U ↔ z ∈ zframe σ τ c P₀ X)
    (hB : ∀ z, z∈Ω ↔ z ∈ whole σ τ c W X) :
    U.filter (fun z => azimuth σ τ P₀ X z ∈ undial P₀ ⁻¹' W) = Ω := by
  ext1 z
  rw [mem_filter,hz,hB]
  constructor
  · rintro ⟨⟨hp,hg,hs⟩,hw⟩
    obtain ⟨ha,hb,-⟩ := (frame_iff hP _).mp hs
    exact ⟨hp,hg,by rwa [Set.mem_preimage,azimuth,back_dial hP ha hb] at hw⟩
  · rintro ⟨hp,hg,hw⟩
    obtain ⟨ha,hb,-⟩ := hf _ hw
    exact ⟨⟨hp,hg,hf.subset hP hw⟩,
      by rwa [Set.mem_preimage,azimuth,back_dial hP ha hb]⟩

theorem take_cell (hE : Module.finrank ℚ E = 2) (hc : c ≠ 0) (hm : 0 < m)
    {M δ : ℝ} {ξ ζ : 𝓞 E} (hξ : primitive c m ξ) (hζ : primitive c m ζ)
    (hB : ∀ z ∈ Ω, gen z.2 = c*z.1)
    (hχ : ∀ χ : MulChar (Fibre E m) ℂ,
      ‖takeCharacter (fun z : GenPair E => ratio c m ξ z.2) lnWt Ω χ -
        trivialMain M χ‖ ≤ δ) :
    |(∑ z ∈ Ω with z.2 - ζ ∈ gen (m:𝓞 E)*c, lnWt z) - M/(phiE E m:ℝ)| ≤ δ := by
  let _ : Finite (Fibre E m) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Fibre E m) by
      rw [fibre_card hE]; positivity)).2
  let _ : Fintype (MulChar (Fibre E m) ℂ) := Fintype.ofFinite _
  let u := (hξ.unit hc hζ).unit
  have he : Ω.filter (fun z => z.2-ζ ∈ gen (m:𝓞 E)*c) =
      Ω.filter (fun z => ratio c m ξ z.2 = (u:Fibre E m)) := by
    apply Finset.filter_congr
    intro z hz
    have hh : z.2 ∈ c := (Ideal.span_singleton_le_iff_mem c).mp
      ((hB z hz).le.trans Ideal.mul_le_left)
    exact (hξ.congr hc hh (primitive.mem hζ)).symm
  rw [he]
  exact uniform_cell _ _ _ hχ u

def Estimate (σ τ : E →+* ℂ) (c : Ideal (𝓞 E)) (T : Set RP) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∀ j n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ Ω : Finset (GenPair E), (∀ z, z∈Ω ↔ z ∈ whole σ τ c T X) ∧
    ∀ m : ℕ, 0 < m → (Ideal.absNorm (gen (m:𝓞 E)):ℝ) ≤ Real.log X ^ j →
    ∀ ζ : 𝓞 E, primitive c m ζ →
    |(∑ z ∈ Ω with z.2 - ζ ∈ gen (m:𝓞 E)*c, lnWt z) - W*(X:ℝ)^2/(phiE E m:ℝ)| ≤
      C*(X:ℝ)^2 / Real.log X ^ n

theorem from_modes (hM : ModeSW σ τ P₀ u₀ c)
    (hp : PlacePair σ τ) (hu : Period σ τ u₀ P₀)
    (hE : Module.finrank ℚ E = 2) (hc : c ≠ 0)
    (hfin : ∀ X : ℕ, 0 < X → (zframe σ τ c P₀ X).Finite)
    (ht₀ : Quadrant W) (ht : Slim W) (hf : Fits P₀ W) :
    Estimate σ τ c W := by
  obtain ⟨B,hB,hb⟩ := hM
  obtain ⟨L,hL⟩ := ht _ hu.1 hf
  let T := W
  have hw : 0 < volume.real T := ht₀.2.2.1
  refine ⟨B * volume.real T,mul_pos hB hw,?_⟩
  intro j n
  obtain ⟨C,hC,hc'⟩ := hb j (n+1) (Nat.succ_pos _)
  have hctrl := hL.controls (Λ:=GenPair E) hB.le hC (planeWeight_ae hu.1)
  let D := windowCost B C ((planeWeight P₀).real Set.univ) L
  have hD : 0 ≤ D := windowCost_nn hB.le hC measureReal_nonneg hL.1
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,ReciprocalSums.MeanValues.Lattice.log_eventually 1,hc',
    (log_pow_top n).eventually hctrl] with X hX hlog hi hh
  let U := (hfin X hX).toFinset
  have hz : ∀ z, z ∈ U ↔ z ∈ zframe σ τ c P₀ X := fun _ => Set.Finite.mem_toFinset _
  have hwf : (whole σ τ c W X).Finite := (hfin X hX).subset
    (fun _ hz => ⟨hz.1,hz.2.1,hf.subset hu.1 hz.2.2⟩)
  let Ω := hwf.toFinset
  have hΩ : ∀ z, z∈Ω ↔ z ∈ whole σ τ c W X := fun _ => Set.Finite.mem_toFinset _
  refine ⟨Ω,hΩ,?_⟩
  intro m hm hsize ζ hζ
  obtain ⟨ξ,hξ,hξ'⟩ := hi m hm hsize ⟨ζ,hζ⟩
  apply take_cell hE hc hm hξ hζ (fun z h => ((hΩ z).mp h).2.1)
  intro χ
  have hs := hξ' U hz
  rw [pow_mul,pow_mul] at hs
  let a := Real.log X ^ (n+1)
  have ha : 1 ≤ a := one_le_pow₀ hlog
  have hω := hs.OK hp hu hE hm hc hξ hz χ (freq_le ha)
  have hω₀ := hs.OK hp hu hE hm hc hξ hz 1 (freq_le ha)
  rw [←frameW_norm hE hm c ξ χ, twist_one,show
      trivialMain (B*(X:ℝ)^2) (1:MulChar (Fibre E m) ℂ) = ((B*(X:ℝ)^2:ℝ):ℂ) by
      simp [trivialMain]] at hω₀
  have hbound := hh ((X:ℝ)^2) (sq_nonneg _) U (azimuth σ τ P₀ X)
    (frameW c m ξ χ) (fun z => ‖frameW c m ξ χ z‖) _
    (trivialMain (B*(X:ℝ)^2) χ) (azimuth_mem hu.1 hz) (fun _ _ => le_rfl)
      (main_norm (by positivity) _) (twist_le u₀ m χ) hω₀ hω
  have he : trivialMain (B*(X:ℝ)^2) χ * (volume.real T:ℂ) =
      trivialMain (B * volume.real T * (X:ℝ)^2) χ := by
    by_cases h : χ=1 <;> simp [trivialMain,h]; ring
  rw [true_window hu.1 hf hz hΩ,
    hf.weight hu.1 ht₀.1.measurableSet,he] at hbound
  exact hbound.trans (div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg _))
    (pow_pos (by linarith : 0 < Real.log X) _) (pow_le_pow_right₀ hlog (Nat.le_succ _)))


theorem estimate (hE : Module.finrank ℚ E = 2) (hc : c ≠ 0)
    (hp : PlacePair σ τ) (ho : 0 < orient e β) (hn : s ≠ t)
    (hσ : ∀ α, σ (incl E α) = (arch e β s α:ℂ))
    (hτ : ∀ α, τ (incl E α) = (arch e β t α:ℂ))
    (hw : Quadrant W) (ht : Slim W) : Estimate σ τ c W := by
  obtain ⟨v,L,hv⟩ := hp.period
  obtain ⟨u,P,hu,hf⟩ := fit_period hv hw
  have H := modes_of_angular (angular_of_hecke (angle_sw (prime_angle_of_lambda sunLambda)))
  exact from_modes (H E hE σ τ hp u P hu c hc) hp hu hE hc
    (fun _ hx => finite_frame hn hx ho hc hσ hτ) hw ht hf

end ReciprocalSums.CrossSector
