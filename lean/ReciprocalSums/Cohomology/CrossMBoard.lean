import ReciprocalSums.Cohomology.CrossMMod
import ReciprocalSums.DescentCohomology.CTBoard

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.DescentCohomology.First (away Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine NumberField
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N r : ℕ} {F : K →+* ℚ_[2]} {s v : Γ K → ℕ}
    (z : RadicalFrame m₀ m₁)

open ReciprocalSums.DescentCohomology.Spread (Sheets)
open CTSplit (GeomTwo)
variable (x : Sheets r s ρ N F)

def line (σ : Γ K) (i : ℕ) : GeomTwo m₀ m₁ :=
  if i≤r then (signs z).symm (fun w => coeff (r-i) ((x w).val σ)) else 0

theorem line_high (σ : Γ K) {i : ℕ} (hi : r < i) : line z x σ i=0 := by
  rw [line,ite_eq_right (not_le.mpr hi)]

theorem line_get (σ : Γ K) (w : Bool) {i : ℕ} (hi : i≤r) :
    signs z (line z x σ i) w = coeff (r-i) ((x w).val σ) := by
  rw [line,ite_eq_left hi,AddEquiv.apply_symm_apply]

theorem line_zero {σ : Γ K} (hz : ∀ w : Bool, (x w).val σ=0) (i : ℕ) :
    line z x σ i=0 := by
  apply (signs z).injective
  funext w
  by_cases hi : i≤r
  · rw [line_get _ _ _ _ hi,hz,map_zero,map_zero]; rfl
  rw [line_high _ _ _ (not_le.mp hi)]

theorem line_local (i : ℕ) : Loc (fun σ => line z x σ i) := by
  intro σ
  have he := eventually_all.mpr (fun w : Bool =>
    ((x w).property.1 (r-i) (Nat.sub_le r i)).1 σ)
  filter_upwards [he] with τ ht
  unfold line
  have hh : (fun w => coeff (r-i) ((x w).val τ))=(fun w => coeff (r-i) ((x w).val σ)) :=
    funext ht
  rw [hh]

theorem line_coc (h : r≤b) (σ τ : Γ K) (i : ℕ) :
    line z x (σ*τ) i = line z x σ i +
      ∑ j ∈ Finset.range (b+1), (s σ).choose j • line z x τ (i+j) := by
  by_cases hi : i≤r
  · apply (signs z).injective
    funext w
    rw [map_add,Pi.add_apply,map_sum,Finset.sum_apply,
      line_get _ _ _ _ hi,line_get _ _ _ _ hi,
      ((x w).property.1 (r-i) (Nat.sub_le _ _)).2 σ τ,map_add,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l =>
      coeff j (ReciprocalSums.TameSymbols.twist (s σ)) * coeff l ((x w).val τ))]
    congr 1
    rw [←Finset.sum_subset (Finset.range_mono
      (show r-i+1≤b+1 by omega)) (f:=fun j =>
        signs z ((s σ).choose j • line z x τ (i+j)) w) (by
          intro j _ hj
          rw [Finset.mem_range] at hj
          rw [line_high _ _ _ (by omega),smul_zero,map_zero,Pi.zero_apply])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul,ReciprocalSums.DescentCohomology.Spread.twist_at,
      line_get _ _ _ _ (by omega),show r-(i+j)=r-i-j by omega]
  have hz : ∀ j, line z x τ (i+j)=0 := fun j => line_high _ _ _ (by omega)
  simp only [line_high z x (σ*τ) (not_le.mp hi),line_high z x σ (not_le.mp hi),
    hz,smul_zero,Finset.sum_const_zero,add_zero]

def slab (σ : Γ K) : Board m₀ m₁ := fun i j =>
  if j=0 then (line z x σ i).val else 0

theorem slab_zero {σ : Γ K} (hz : ∀ w : Bool, (x w).val σ=0) :
    slab z x σ=0 := by
  funext i j
  simp [slab,line_zero z x hz]

theorem slab_two (σ : Γ K) (i j : ℕ) :
    (2:ℕ) • slab z x σ i j=0 := by
  unfold slab
  split
  · exact (line z x σ i).property
  exact smul_zero _

theorem slab_wave (v : Γ K → ℕ) (n : ℕ) (h : r≤b) (σ τ : Γ K) :
    slab z x (σ*τ)=slab z x σ + wave ρ s v b n σ (slab z x τ) := by
  funext i j
  rw [Pi.add_apply,Pi.add_apply,wave_apply]
  have he (k : ℕ) :
      (∑ l ∈ Finset.range (n+1), (v σ).choose l •
          G5.CTSk.act (stable m₀ m₁) (ρ σ).val (slab z x τ (i+k) (j+l)))=slab z x τ (i+k) j := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n)),
      Nat.choose_zero_right,one_smul,Nat.add_zero]
    · exact geom_fixed_of_two (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne' _
        (by rw [←two_smul ℕ];exact slab_two _ _ _ _ _) _
    intro l _ hl
    rw [slab,ite_eq_right (show ¬j+l=0 by omega),G5.CTSk.act_zero,nsmul_zero]
  simp only [he]
  by_cases hj : j=0
  · subst j
    have hc := congrArg (byTwo (Geom m₀ m₁)).ker.subtype (line_coc z x h σ τ i)
    rw [map_add,map_sum] at hc
    simp only [map_nsmul] at hc
    simp only [slab]
    exact hc
  simp only [slab,ite_eq_right hj,nsmul_zero,Finset.sum_const_zero,add_zero]

def mount (v : Γ K → ℕ) (n : ℕ) (ha : 0<a) (hb : r≤b) :
    Strict m₀ m₁ ρ s v (away ρ N) F a b n :=
  ⟨slab z x,by
    refine ⟨?_,?_,?_,fun σ hσ => slab_zero z x (fun w => (x w).property.2.1 σ hσ),
      fun σ => slab_zero z x (fun w => (x w).property.2.2.1 σ),slab_wave z x v n hb⟩
    · intro σ i j
      rw [show (2:ℕ)^a=2^(a-1)*2 by rw [←pow_succ,Nat.sub_add_cancel ha],mul_smul,slab_two,smul_zero]
    · intro σ i j hij
      by_cases hj : j=0
      · simp [slab,line_high z x σ (show r < i by omega)]
      simp only [slab,ite_eq_right hj]
    intro i j σ
    filter_upwards [line_local z x i σ] with τ ht
    change slab z x τ i j=slab z x σ i j
    rw [slab,slab,ht]⟩

theorem mount_killed (v : Γ K → ℕ) (n : ℕ) (ha : 0<a) (hb : r≤b) :
    (2:ℕ) • mount z x v n ha hb=0 := by
  apply Subtype.ext
  funext σ i j
  exact slab_two _ _ _ _ _

theorem mount_u (v : Γ K → ℕ) (n : ℕ) (ha : 0<a) (hb : r≤b) :
    U (mount z x v n ha hb)=0 := by
  apply Subtype.ext
  funext σ i j
  rw [u_apply]
  change slab z x σ i (j+1)=0
  rw [slab,ite_eq_right (Nat.succ_ne_zero j)]

theorem mount_injective (v : Γ K → ℕ) (n : ℕ) (ha : 0<a) (hb : r≤b) :
    Function.Injective (fun x : Sheets r s ρ N F => mount z x v n ha hb) := by
  intro x y h
  funext w
  apply Subtype.ext
  funext σ
  ext i
  by_cases hi : i≤r
  · have hv : (line z x σ (r-i)).val=(line z y σ (r-i)).val :=
      congrArg (fun c : Strict m₀ m₁ ρ s v (away ρ N) F a b n => c.val σ (r-i) 0) h
    have hh := congrArg (fun l => signs z l w) (show line z x σ (r-i)=line z y σ (r-i)
      from Subtype.ext hv)
    change signs z (line z x σ (r-i)) w=signs z (line z y σ (r-i)) w at hh
    rwa [line_get _ _ _ _ (Nat.sub_le _ _),line_get _ _ _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self hi] at hh
  exact ((x w).property.2.2.2 σ i (not_le.mp hi)).trans
    ((y w).property.2.2.2 σ i (not_le.mp hi)).symm

section Volume
open ReciprocalSums.DescentCohomology.Glue ReciprocalSums.DescentCohomology.Tame ReciprocalSums.TateModule

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem sheets_finite (ha : 0<a) (hb : r≤b)
    (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Strict m₀ m₁ ρ s v (away ρ N) F a b n))
    (hs : ReciprocalSums.DescentCohomology.Wing.Sees (shifts m₀ m₁ ρ s v (away ρ N) F a b n) l)
    (z : RadicalFrame m₀ m₁) :
    Finite (ReciprocalSums.DescentCohomology.Tame.Scalar r (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F) := by
  have ho : Finite (Sheets r s ρ N F) :=
    ReciprocalSums.DescentCohomology.Volume.finite _ l hs (fun y => mount z y v n ha hb)
      (mount_injective z v n ha hb) (fun y => mount_killed z y v n ha hb)
      (fun y => mount_u z y v n ha hb)
  exact Finite.of_injective (fun y => (fun _ : Bool => y) : _ → Sheets r s ρ N F)
    (fun _ _ h => congrFun h false)

theorem sheet_volume (ha : 0<a) (hb : r≤b) (z : RadicalFrame m₀ m₁)
    (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Strict m₀ m₁ ρ s v (away ρ N) F a b n))
    (hs : ReciprocalSums.DescentCohomology.Wing.Sees (shifts m₀ m₁ ρ s v (away ρ N) F a b n) l)
    {e : ℕ}
    (hc : 2^e ≤ Nat.card (ReciprocalSums.DescentCohomology.Tame.Scalar r (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F))
    (R : Matrix J J Sheet)
    (hr : ∀ j y, ReciprocalSums.DescentCohomology.Wing.row (shifts m₀ m₁ ρ s v (away ρ N) F a b n) l (R j) y=0) :
    (X:PS)^(2*e) ∣ under (edge R.det) := by
  let : Finite (ReciprocalSums.DescentCohomology.Tame.Scalar r (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F) :=
    sheets_finite ha hb l hs z
  let := Fintype.ofFinite (ReciprocalSums.DescentCohomology.Tame.Scalar r (fun σ => ReciprocalSums.TameSymbols.twist (s σ)) ρ N F)
  have h : 2^(2*e) ≤ Nat.card (Sheets r s ρ N F) := by
    unfold Sheets
    rw [mul_comm 2 e,pow_mul,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
    rw [Nat.card_eq_fintype_card] at hc
    exact Nat.pow_le_pow_left hc 2
  exact ReciprocalSums.DescentCohomology.Volume.bound _ l hs (fun y => mount z y v n ha hb) (mount_injective z v n ha hb)
    (fun y => mount_killed z y v n ha hb) (fun y => mount_u z y v n ha hb) h R hr

variable {L : IntermediateField ℚ AA} [NumberField L]


theorem board_volume [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] {δ ω : 𝓞 K}
    (he : Intertwines ι ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hK : K.fixingSubgroup.index=2)
    (hop : IsOpen (K.fixingSubgroup : Set GI)) (hz : Separated ρ F) (hn : 2≤n)
    (hl : ReciprocalSums.DescentCohomology.First.Cut ρ (bit ρ θ) L)
    (hd : d.Prime) (hm : d%16=7)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hN : N≠0) (hp : p.Prime) (ho : ¬p∣2) (hp' : ¬p∣d) (hf : ¬p∣N)
    (y : K.fixingSubgroup) (hfr : AbsoluteFrob p y.val) (hv : shave 2 (θ y)=1)
    (ha : 0<a) (hB : 3≤b) (z : RadicalFrame m₀ m₁)
    (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Strict m₀ m₁ ρ (ReciprocalSums.DescentCohomology.Artin.project (dir ρ θ n)) v (away ρ (N*p)) F a b r))
    (hs : ReciprocalSums.DescentCohomology.Wing.Sees (shifts m₀ m₁ ρ (ReciprocalSums.DescentCohomology.Artin.project (dir ρ θ n)) v (away ρ (N*p)) F a b r) l)
    (R : Matrix J J Sheet)
    (hr : ∀ j u, ReciprocalSums.DescentCohomology.Wing.row (shifts m₀ m₁ ρ (ReciprocalSums.DescentCohomology.Artin.project (dir ρ θ n)) v
      (away ρ (N*p)) F a b r) l (R j) u=0) :
    (X:PS)^(2*Nat.card (OddPlaces L N)+16) ∣ under (edge R.det) := by
  let : Finite (ReciprocalSums.DescentCohomology.Tame.Scalar 3 (series (dir ρ θ n)) ρ (N*p) F) :=
    sheets_finite ha hB l hs z
  have hc := ReciprocalSums.DescentCohomology.Quartet.actual_size he hρ hθ hK hop hz hn hl hd hm hδ hw hb hN hp ho hp' hf y hfr hv
  rw [show 2*Nat.card (OddPlaces L N)+16=2*(Nat.card (OddPlaces L N)+8) by omega]
  exact sheet_volume ha hB z l hs hc R hr

end Volume
end ReciprocalSums.CrossPrime.Triad.Spread
