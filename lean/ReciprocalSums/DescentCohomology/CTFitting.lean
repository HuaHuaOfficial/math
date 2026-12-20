import ReciprocalSums.DescentCohomology.CTLift
import ReciprocalSums.DescentCohomology.CTStable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Exact integral socle and minimality of the dual coordinates

No assumption of freeness over the two-variable coefficient ring is used.
We work with the simultaneous 2,t kernel, not the full maximal-ideal
socle: u acts by the genuine length-nine jet shift there.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Dual Matrix
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

section Pad

variable (c : Jet m D (pattern v) I F 8)

def pad (σ : Γ K) (i j : ℕ) : Geom m D :=
  if i=0 ∧ j≤8 then (c.val σ (8-j)).val else 0

theorem pad_wave (hn : 8≤n) (σ τ : Γ K) :
    pad c (σ*τ)=pad c σ+wave s v b n σ (pad c τ) := by
  funext i j
  rw [Pi.add_apply,Pi.add_apply,wave_apply]
  by_cases h : i=0 ∧ j≤8
  · obtain ⟨rfl,hj⟩ := h
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · have hi : 8-j≤8 := by omega
      rw [Nat.choose_zero_right,one_smul,zero_add]
      have hc := ((mem_jets.mp c.property).1 (8-j) hi).2 σ τ
      rw [pad,ite_eq_left (And.intro rfl hj),pad,ite_eq_left (And.intro rfl hj),hc,
        AddSubgroup.coe_add]
      apply congrArg ((c.val σ (8-j)).val+·)
      change (fiber m D).subtype
        (∑ k ∈ Finset.range (8-j+1), (coeff k (pattern v σ)).val • move σ (c.val τ (8-j-k)))=_
      rw [map_sum]
      refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (hi.trans hn))) ?_)
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [pattern_action,map_nsmul,pad,ite_eq_left (And.intro
          (show (0:ℕ)=0 from rfl) (by omega)),show 8-j-k=8-(j+k) by omega]
        rfl
      intro k _ hk
      have hk' := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
      rw [pad,ite_eq_right (by omega),act_zero,smul_zero]
    intro k _ hk
    have hp (l : ℕ) : pad c τ (0+k) (j+l)=0 := ite_eq_right (by omega)
    simp only [hp,act_zero,smul_zero,Finset.sum_const_zero]
  have hp (k l : ℕ) : pad c τ (i+k) (j+l)=0 := ite_eq_right (by omega)
  simp only [hp,act_zero,smul_zero,Finset.sum_const_zero,add_zero]
  simp only [pad,ite_eq_right h]

theorem pad_two (σ : Γ K) (i j : ℕ) : (2:ℕ) • pad c σ i j=0 := by
  unfold pad
  split
  · rw [two_smul]
    exact (c.val σ (8-j)).property
  rw [smul_zero]

theorem pad_mem (ha : 0<a) (hn : 8≤n) :
    pad c∈rows m D s v I F a b n := by
  obtain ⟨hc,hw,hf,_⟩ := mem_jets.mp c.property
  refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ hi => ?_,
    fun σ => ?_,pad_wave c hn⟩
  · obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ,mul_smul,pad_two,smul_zero]
  · exact ite_eq_right (by omega)
  · filter_upwards [(hc (8-j) (by omega)).1 σ] with τ ht
    simp only [pad,ht]
  · funext i j
    simp only [pad,hw σ hi (8-j) (by omega),AddSubgroup.coe_zero,ite_self,Pi.zero_apply]
  funext i j
  simp only [pad,hf σ (8-j) (by omega),AddSubgroup.coe_zero,ite_self,Pi.zero_apply]

def point (ha : 0<a) (hn : 8≤n) : Soc m D s v I F a b n := by
  let x : Cell m D s v I F a b n := ⟨pad c,pad_mem c ha hn⟩
  refine ⟨x,?_,?_⟩
  · exact Subtype.ext (funext fun σ => funext fun i => funext fun j => pad_two c σ i j)
  apply Subtype.ext
  funext σ i j
  rw [t_apply]
  exact (show pad c σ (i+1) j=0 from ite_eq_right (by omega))

end Pad

variable (ha : 0<a) (hn : 8≤n) (h : Drops m D v I F n)
include ha

theorem leaf_onto : Function.Surjective (leaf (s:=s) (a:=a) (b:=b) hn h) := by
  intro c
  let y : Soc m D s v I F a b n := point c ha hn
  refine ⟨y,?_⟩
  apply Subtype.ext
  funext σ j
  by_cases hj : j≤8
  · apply Subtype.ext
    change (flipAt y 8 σ j).val=_
    rw [low_val _ _ _ _ hj]
    change pad c σ 0 (8-j)=_
    rw [pad,ite_eq_left (And.intro (show (0:ℕ)=0 from rfl) (by omega)),
      Nat.sub_sub_self hj]
  rw [(leaf hn h y).property.2 σ j (by omega),c.property.2 σ j (by omega)]

def leaf_equiv (ha : 0<a) (hn : 8≤n) (h : Drops m D v I F n) : Soc m D s v I F a b n ≃+ Jet m D (pattern v) I F 8 :=
  AddEquiv.ofBijective (leaf hn h) ⟨leaf_injective hn h,leaf_onto ha hn h⟩

variable {J : Type} [Fintype J] [DecidableEq J]
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (μ : ZMod 2 →+ Dual.Circle)
    (l : J → Dual.Char (Cell m D s v I F a b n))

omit [Fintype J] in
theorem delta_probe (hl : Coordinates hn h e μ l) (i : J) :
    ∃ x : Soc m D s v I F a b n, ∀ j, l j x.val=if j=i then μ 1 else 0 := by
  obtain ⟨x,hx⟩ := leaf_onto (s:=s) (b:=b) ha hn h (e (Pi.single i 1))
  refine ⟨x,fun j => ?_⟩
  rw [hl,hx,e.symm_apply_apply,Pi.single_apply]
  split <;> simp

theorem minimal (hl : Coordinates hn h e μ l) (hμ : Function.Injective μ)
    (d : J → ℕ)
    (hd : ∀ x : Soc m D s v I F a b n, (∑ j, d j • l j x.val)=0) :
    ∀ i, (d i : ZMod 2)=0 := by
  intro i
  obtain ⟨x,hx⟩ := delta_probe ha hn h e μ l hl i
  have hs := hd x
  rw [Finset.sum_eq_single i] at hs
  · rw [hx,ite_eq_left rfl,←map_nsmul,nsmul_eq_mul,mul_one] at hs
    exact hμ (hs.trans μ.map_zero.symm)
  · intro j _ hj
    rw [hx,ite_eq_right hj,smul_zero]
  simp

end ReciprocalSums.DescentCohomology.Artin
end

/-!
# Actual relation lattice at the residual edge

At precision nine the annihilator test sees every row, including rows
with high u-adic valuation. The full relation lattice over F₂[[u]]
is generated by the displayed pencil; no equality of its entries with
another presentation is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Nine
open Matrix PowerSeries ReciprocalSums.TameSymbols
open scoped Classical
variable {J L : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J PS}

theorem Test.factor (h : Test A) (B : Matrix L J PS)
    (kle : ∀ x, (∀ j, X^9 ∣ (A *ᵥ x) j) → ∀ i, X^9 ∣ (B *ᵥ x) i) :
    ∃ C : Matrix L J PS, B=C*A := by
  choose w hw using fun j => h.solve ((1 : Matrix J J PS).col j)
  let W : Matrix J J PS := Matrix.of (fun i j => w j i)
  have hW : A*W=(X:PS)^8 • (1 : Matrix J J PS) := by
    exact Matrix.ext fun i j => congrFun (hw j) i
  have hW' (x : J → PS) : W *ᵥ (A *ᵥ x)=(X:PS)^8 • x := by
    apply Matrix.mulVec_injective_of_det_ne_zero h.nonzero
    rw [mulVec_mulVec,hW,smul_mulVec,one_mulVec,mulVec_smul]
  have hd (i : L) (j : J) : X^8 ∣ (B*W) i j := by
    have hz : ∀ k, X^9 ∣ (A *ᵥ ((X:PS) • w j)) k := by
      intro k
      rw [mulVec_smul,hw,smul_smul,←pow_succ',Pi.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    obtain ⟨v,hv⟩ := kle _ hz i
    refine ⟨v,mul_left_cancel₀ (X_ne_zero (R:=ZMod 2)) ?_⟩
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,
      show (X:PS)^9=X*X^8 from pow_succ' _ _,mul_assoc] at hv
    exact hv
  choose u hu using hd
  let C : Matrix L J PS := Matrix.of u
  have he : B*W=(X:PS)^8 • C := Matrix.ext hu
  refine ⟨C,Matrix.ext_iff_mulVec.mpr fun x => ?_⟩
  have hz := congrArg (fun R : Matrix L J PS => R *ᵥ (A *ᵥ x)) he
  change (B*W) *ᵥ (A *ᵥ x)=((X:PS)^8 • C) *ᵥ (A *ᵥ x) at hz
  rw [←mulVec_mulVec,hW',mulVec_smul,smul_mulVec,mulVec_mulVec] at hz
  exact funext fun i => mul_left_cancel₀ (pow_ne_zero 8 (X_ne_zero (R:=ZMod 2)))
    (congrFun hz i)

end ReciprocalSums.DescentCohomology.Nine

namespace ReciprocalSums.DescentCohomology.Wires
open Matrix PowerSeries ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.DescentCohomology.Nine
open scoped Classical
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    {J L : Type} [Fintype J] [DecidableEq J]
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D P I F 8)

theorem all_rows (he : Test (pencil e)) (B : Matrix L J PS) :
    (∀ v : Jet m D P I F 8, ∀ i, X^9 ∣ (B *ᵥ pack e v) i) ↔
      ∃ C : Matrix L J PS, B=C*pencil e := by
  constructor
  · intro h
    apply he.factor B
    intro x hx i
    let v := track e x 8
    obtain ⟨hp,ht⟩ := pack_kernel e v
    have hc := (kernel_iff e x _ hx hp).mp ht.symm
    have hz : X^9 ∣ (B *ᵥ (x-pack e v)) i := by
      apply Finset.dvd_sum
      exact fun j _ => dvd_mul_of_dvd_right (hc j) _
    rw [mulVec_sub,Pi.sub_apply] at hz
    simpa only [sub_add_cancel] using dvd_add hz (h v i)
  rintro ⟨C,rfl⟩ v i
  rw [←mulVec_mulVec]
  apply Finset.dvd_sum
  exact fun j _ => dvd_mul_of_dvd_right ((pack_kernel e v).1 j) _

theorem block_nilpotent : IsNilpotent (block e) := by
  have hx (x : J → ZMod 2) (k : ℕ) :
      e ((block e)^k *ᵥ x)=(up^k) (e x) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mulVec];rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',←mulVec_mulVec,block_action,mul_apply_eq_comp,←ih]
      rfl
  refine ⟨9,Matrix.ext_iff_mulVec.mpr fun x => e.injective ?_⟩
  rw [hx,zero_mulVec,e.map_zero]
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤8
  · change ((up^9) (e x)).val σ i=0
    rw [up_pow _ _ _ _ hi,ite_eq_right (by omega : ¬9 ≤ i)]
  exact ((up^9) (e x)).property.2 σ i (by omega)

theorem exact_order : (pencil e).det=(X:PS)^Fintype.card J := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (block_nilpotent e)
  have hp : (block e).charpoly=Polynomial.X^Fintype.card J :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp h)
  let q : Polynomial (ZMod 2) →+* PS := Polynomial.coeToPowerSeries.ringHom
  have hc : q.mapMatrix (block e).charmatrix=pencil e := by
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,charmatrix_apply,map_sub]
    by_cases he : i=j
    · subst j
      simp [pencil,q]
    simp [pencil,q,he]
  rw [←hc,←RingHom.map_det,←Matrix.charpoly,hp,map_pow]
  exact congrArg (fun u : PS => u^Fintype.card J) Polynomial.coe_X

theorem order_lower (he : Test (pencil e)) (B : Matrix J J PS)
    (hB : ∀ v : Jet m D P I F 8, ∀ i, X^9 ∣ (B *ᵥ pack e v) i) :
    X^Fintype.card J ∣ B.det := by
  obtain ⟨C,rfl⟩ := (all_rows e he B).mp hB
  rw [Matrix.det_mul,exact_order]
  exact dvd_mul_left _ _

end ReciprocalSums.DescentCohomology.Wires
end

/-!
# The full residual relation module of the actual Artin dual

Generators are taken on the geometric cochains over the same field, not
on an abstract group of matching order. A power-series row is evaluated
on their u-translates, and is a residual relation when that character is
twice a character plus the t-translate of a character. This is tested in
the actual character group of the whole finite-precision cohomology.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J L : Type} [Fintype J] [DecidableEq J]
    (l : J → Dual.Char (Cell m D s v I F a b n))

def glyph (w : J → PS) : Dual.Char (Cell m D s v I F a b n) where
  toFun x := ∑ j, ∑ d ∈ Finset.range (n+1),
    (coeff d (w j)).val • l j ((U^d) x)
  map_zero' := by simp
  map_add' x y := by simp only [map_add,smul_add,Finset.sum_add_distrib]

def IsRow (w : J → PS) : Prop :=
  ∃ g k : Dual.Char (Cell m D s v I F a b n),
    ∀ x, glyph l w x=(2:ℕ) • g x + k (T x)

omit [DecidableEq J] in
theorem row_iff (w : J → PS) :
    IsRow l w ↔ ∀ x : Soc m D s v I F a b n, glyph l w x.val=0 := by
  constructor
  · rintro ⟨g,k,h⟩ x
    rw [h,←map_nsmul,x.property.1,x.property.2,map_zero,map_zero,add_zero]
  exact fun h => Dual.split T (glyph l w) (fun x hx ht => h ⟨x,hx,ht⟩)

variable (ha : 0 < a) (hn : 8 ≤ n) (h : Drops m D v I F n)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (μ : ZMod 2 →+ Dual.Circle)
    (hl : Coordinates hn h e μ l) (hμ : Function.Injective μ)

include hl
omit [Fintype J] [DecidableEq J] in
theorem digit_apply (x : Soc m D s v I F a b n) (j : J) (d : ℕ) :
    l j ((U^d) x.val)=μ (e.symm ((up^d) (leaf hn h x)) j) := by
  induction d generalizing x with
  | zero => exact hl j x
  | succ d ih =>
    rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
    have hh := ih (step x)
    rw [leaf_step] at hh
    exact hh

omit [DecidableEq J] in
theorem row_apply (x : Soc m D s v I F a b n) (B : Matrix L J PS) (i : L) :
    glyph l (B i) x.val=μ (coeff 8 ((B *ᵥ pack e (leaf hn h x)) i)) := by
  change ∑ j, ∑ d ∈ Finset.range (n+1),
    (coeff d (B i j)).val • l j ((U^d) x.val) = _
  rw [Matrix.mulVec_apply_eq_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_).symm ?_
  · intro d _ hd
    have hd' := Nat.le_of_not_gt (mt Finset.mem_range.mpr hd)
    have hz : (U^d) x.val=0 := by
      rw [show d=d-8+8 by omega,pow_add,mul_apply_eq_comp,
        u_low hn h _ x.property.1 x.property.2,map_zero]
    rw [hz,map_zero,smul_zero]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_range.mp hd
    change _=μ (coeff d (B i j)*coeff (8-d) (pack e (leaf hn h x) j))
    rw [pack,coeff_mk,Nat.sub_sub_self (by omega : d≤8),digit_apply l hn h e μ hl,
      ←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

include ha hμ

theorem full_rows (he : Test (pencil e)) (B : Matrix L J PS) :
    (∀ i, IsRow l (B i)) ↔ ∃ C : Matrix L J PS, B=C*pencil e := by
  constructor
  · intro hb
    have ht (x : J → PS) (hx : ∀ i, X^9 ∣ (pencil e *ᵥ x) i) (i : L) :
        coeff 8 ((B *ᵥ x) i)=0 := by
      let y := track e x 8
      obtain ⟨w,hw⟩ := leaf_onto (s:=s) (b:=b) ha hn h y
      have hz := (row_iff l _).mp (hb i) w
      rw [row_apply l hn h e μ hl,hw] at hz
      have hz' := hμ (hz.trans μ.map_zero.symm)
      obtain ⟨hp,ht⟩ := pack_kernel e y
      have hd := (kernel_iff e x _ hx hp).mp ht.symm
      have hc : X^9 ∣ (B *ᵥ (x-pack e y)) i := by
        apply Finset.dvd_sum
        exact fun j _ => dvd_mul_of_dvd_right (hd j) _
      rw [mulVec_sub,Pi.sub_apply] at hc
      have hw' := X_pow_dvd_iff.mp hc 8 (by decide)
      rwa [map_sub,hz',sub_zero] at hw'
    apply he.factor B
    intro x hx i
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    have hw := ht ((X:PS)^(8-j) • x)
      (fun k => by rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
                   exact dvd_mul_of_dvd_right (hx k) _) i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hw
    have hm := coeff_X_pow_mul ((B *ᵥ x) i) (8-j) j
    rw [Nat.add_sub_of_le (by omega : j ≤ 8)] at hm
    exact hm.symm.trans hw
  intro hb i
  apply (row_iff l _).mpr
  intro x
  rw [row_apply l hn h e μ hl,X_pow_dvd_iff.mp
    ((all_rows e he B).mpr hb (leaf hn h x) i) 8 (by decide),map_zero]

omit ha hn h hl hμ in
def maximal (l : J → Dual.Char (Cell m D s v I F a b n)) : Set PS :=
  {f | ∃ B : Matrix J J PS, (∀ i, IsRow l (B i)) ∧ f=B.det}

/-- The projected ideal is independent of the lifts, not just of the
chosen square submatrix. -/
theorem fitting (he : Test (pencil e)) :
    Ideal.span (maximal l)=Ideal.span { (X:PS)^Fintype.card J } := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨B,hB,rfl⟩
    exact Ideal.mem_span_singleton.mpr (order_lower e he B
      ((all_rows e he B).mpr ((full_rows l ha hn h e μ hl hμ he B).mp hB)))
  apply Ideal.span_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst f
  exact Ideal.subset_span ⟨pencil e,
    (full_rows l ha hn h e μ hl hμ he _).mpr ⟨1,(Matrix.one_mul _).symm⟩,(exact_order e).symm⟩

end ReciprocalSums.DescentCohomology.Artin
end
