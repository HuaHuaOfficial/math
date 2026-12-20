import ReciprocalSums.DescentCohomology.CTArtin

/-!
# Reduction on the actual geometric two-variable cocycle group

The joint kernel of 2 and t maps injectively and u-equivariantly into
the same strict length-nine jet, even for arbitrarily large u precision
allowed by the tame projection. The high moments vanish by the actual
eight-step transition, not by truncating the input artificially.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.ResidualRepresentations
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter ReciprocalSums.DescentCohomology.Wires
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

def pattern (v : Γ K → ℕ) (σ : Γ K) : PS := twist (v σ)

theorem pattern_digit (v : Γ K → ℕ) (σ : Γ K) (i : ℕ) :
    coeff i (pattern v σ)=((v σ).choose i : ZMod 2) := by
  have h : (1 + X : PS) ^ (v σ) =
      (((1 : Polynomial (ZMod 2)) + Polynomial.X) ^ (v σ)).toPowerSeries := by simp
  rw [pattern,twist,h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem pattern_action (v : Γ K → ℕ) (σ : Γ K) (i : ℕ) (y : fiber m D) :
    (coeff i (pattern v σ)).val • y=(v σ).choose i • y := by
  let : Module (ZMod 2) (fiber m D) := AddCommGroup.zmodModule
    (fun y => by rw [two_smul];exact Subtype.ext y.property)
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod 2),ZMod.natCast_zmod_val,pattern_digit,
      Nat.cast_smul_eq_nsmul]

abbrev Cell (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := Strict m D s v I F a b n

def fixed (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : AddSubgroup (Cell m D s v I F a b n) where
  carrier := {x | (2:ℕ) • x=0 ∧ T x=0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h,g⟩ ⟨h',g'⟩
    exact ⟨by rw [smul_add,h,h',zero_add],by rw [map_add,g,g',zero_add]⟩
  neg_mem' := by
    rintro x ⟨h,g⟩
    exact ⟨by rw [smul_neg,h,neg_zero],by rw [map_neg,g,neg_zero]⟩

abbrev Soc (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := ↥(fixed m D s v I F a b n)

variable (x : Soc m D s v I F a b n)

def step : Soc m D s v I F a b n →+ Soc m D s v I F a b n where
  toFun x := ⟨U x.val,by
    obtain ⟨h,g⟩ := x.property
    exact ⟨by rw [←map_nsmul,h,map_zero],by rw [commute,g,map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero U)
  map_add' _ _ := Subtype.ext (map_add U _ _)

theorem two (σ : Γ K) (i j : ℕ) : x.val.val σ i j+x.val.val σ i j=0 := by
  have h : x.val+x.val=0 := by simpa only [two_smul] using (show (2:ℕ) • x.val=0 from x.property.1)
  exact congrArg (fun z : Cell m D s v I F a b n => z.val σ i j) h

theorem upper (σ : Γ K) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    x.val.val σ i j=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (t_apply x.val σ k j).symm.trans
    (congrArg (fun z : Cell m D s v I F a b n => z.val σ k j) x.property.2)

def flipAt (k : ℕ) (σ : Γ K) (j : ℕ) : fiber m D :=
  if j≤k then ⟨x.val.val σ 0 (k-j),two x _ _ _⟩ else 0

theorem low_val (k : ℕ) (σ : Γ K) (j : ℕ) (hj : j ≤ k) :
    (flipAt x k σ j).val=x.val.val σ 0 (k-j) := by
  rw [flipAt,ite_eq_left hj]

theorem wave_low {k : ℕ} (hk : k≤n) (h : ∀ σ j, k < j → x.val.val σ 0 j=0)
    (σ τ : Γ K) (i : ℕ) (hi : i≤k) :
    wave s v b n σ (x.val.val τ) 0 (k-i)=
      (turn (pattern v) σ (flipAt x k τ) i).val := by
  rw [wave_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [Nat.choose_zero_right,one_smul,zero_add,turn]
    change _ = (fiber m D).subtype
      (∑ j ∈ Finset.range (i+1), (coeff j (pattern v σ)).val • move σ (flipAt x k τ (i-j)))
    rw [map_sum]
    symm
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
      (hi.trans hk))) ?_)
    · apply Finset.sum_congr rfl
      intro j hj
      have hji := Finset.mem_range.mp hj
      rw [pattern_action,map_nsmul]
      change (v σ).choose j • act m D σ (flipAt x k τ (i-j)).val=_
      rw [low_val _ _ _ _ (by omega),show k-(i-j)=k-i+j by omega]
    · intro j _ hj
      have hji := Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)
      rw [h τ _ (by omega),act_zero,smul_zero]
  · intro l _ hl
    have ht (j : ℕ) : x.val.val τ (0+l) j=0 := upper x τ (by omega) j
    simp only [ht,act_zero,smul_zero,Finset.sum_const_zero]

theorem is_jet {k : ℕ} (hk : k≤n) (h : ∀ σ j, k < j → x.val.val σ 0 j=0) :
    flipAt x k ∈ jets m D (pattern v) I F k := by
  obtain ⟨_,_,hl,ho,hf,hc⟩ := x.val.property
  refine mem_jets.mpr ⟨fun j hj => ⟨?_,?_⟩,?_,?_,?_⟩
  · intro σ
    filter_upwards [hl 0 (k-j) σ] with τ he
    exact Subtype.ext ((low_val x _ _ j hj).trans (he.trans (low_val x _ _ j hj).symm))
  · intro σ τ
    apply Subtype.ext
    rw [low_val _ _ _ _ hj,AddSubgroup.coe_add,low_val _ _ _ _ hj,hc,Pi.add_apply,
      Pi.add_apply,wave_low x hk h σ τ j hj]
  · intro σ hh j hj
    apply Subtype.ext
    rw [low_val _ _ _ _ hj,ho σ hh]
    rfl
  · intro σ j hj
    apply Subtype.ext
    rw [low_val _ _ _ _ hj,hf]
    rfl
  intro σ j hj
  rw [flipAt,ite_eq_right (not_le.mpr hj)]

def Drops (m D : K) (v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) : Prop :=
  ∀ (j : ℕ), j+8 ≤ n → ∀ (e : j ≤ n),
    trim (m:=m) (D:=D) (P:=pattern v) (I:=I) (F:=F) e = 0

variable (hn : 8≤n) (h : Drops m D v I F n)
include hn h

theorem short (σ : Γ K) (i : ℕ) (hi : 7 < i) : x.val.val σ 0 i=0 := by
  by_cases ht : n < i
  · exact x.val.property.2.1 σ 0 i (Or.inr ht)
  let y : cycles m D (pattern v) I F n :=
    ⟨(flipAt x n,0),(is_jet x le_rfl (fun τ j hj =>
      x.val.property.2.1 τ 0 j (Or.inr hj))).1⟩
  have he : QuotientAddGroup.mk (trimCycles (show n-8 ≤ n by omega) y) =
      (0 : StrictH1 m D (pattern v) I F (n-8)) := by
    change trim (show n-8 ≤ n by omega)
      (QuotientAddGroup.mk y : StrictH1 m D (pattern v) I F n)=0
    rw [h _ (by omega)]
    rfl
  rw [QuotientAddGroup.eq_zero_iff] at he
  have hz : flipAt x n σ (n-i) = ReciprocalSums.ResidualRepresentations.boundary (pattern v) 0 σ (n-i) :=
    he σ _ (by omega : n-i ≤ n-8)
  rw [ReciprocalSums.ResidualRepresentations.boundary,turn_zero,Pi.zero_apply,sub_zero] at hz
  have hz' : (flipAt x n σ (n-i)).val=0 := congrArg Subtype.val hz
  rwa [low_val _ _ _ _ (by omega),Nat.sub_sub_self (by omega : i ≤ n)] at hz'

def leaf (hn : 8≤n) (h : Drops m D v I F n) :
    Soc m D s v I F a b n →+ Jet m D (pattern v) I F 8 where
  toFun x := ⟨flipAt x 8,is_jet x hn (fun σ j hj => short x hn h σ j (by omega))⟩
  map_zero' := by
    apply Subtype.ext
    funext σ j
    change flipAt (0 : Soc m D s v I F a b n) 8 σ j=0
    by_cases hj : j≤8
    · apply Subtype.ext
      rw [low_val _ _ _ _ hj]
      rfl
    rw [flipAt,ite_eq_right hj]
  map_add' x y := by
    apply Subtype.ext
    funext σ j
    change flipAt (x+y) 8 σ j = flipAt x 8 σ j+flipAt y 8 σ j
    by_cases hj : j≤8
    · apply Subtype.ext
      rw [AddSubgroup.coe_add,low_val _ _ _ _ hj,low_val _ _ _ _ hj,low_val _ _ _ _ hj]
      rfl
    simp only [flipAt,ite_eq_right hj,add_zero]

theorem leaf_injective : Function.Injective
    (leaf (s:=s) (a:=a) (b:=b) hn h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply Subtype.ext
  apply Subtype.ext
  funext σ i j
  change y.val.val σ i j=0
  by_cases hi : i=0
  · subst i
    by_cases hj : j≤8
    · have hz := congrArg (fun z : Jet m D (pattern v) I F 8 => (z.val σ (8-j)).val) hy
      change (flipAt y 8 σ (8-j)).val=0 at hz
      rwa [low_val _ _ _ _ (by omega),Nat.sub_sub_self hj] at hz
    exact short y hn h σ j (by omega)
  exact upper y σ (by omega) j

theorem leaf_step : leaf hn h (step x)=forward (leaf hn h x) := by
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤8
  · apply Subtype.ext
    rw [show (leaf hn h (step x)).val σ i=flipAt (step x) 8 σ i from rfl,
      low_val _ _ _ _ hi]
    change (U x.val).val σ 0 (8-i)=_
    rw [u_apply]
    cases i with
    | zero => rw [forward_zero];exact short x hn h σ 9 (by decide)
    | succ j =>
      rw [forward_succ _ _ j (by omega)]
      change _=(flipAt x 8 σ j).val
      rw [low_val _ _ _ _ (by omega),show 8-(j+1)+1=8-j by omega]
  rw [(leaf hn h (step x)).property.2 _ _ (by omega),
    (forward (leaf hn h x)).property.2 _ _ (by omega)]

end ReciprocalSums.DescentCohomology.Artin
