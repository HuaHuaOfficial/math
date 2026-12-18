import DotsCTVolume

/-!
# Every integral row sees the same finite residual action

The bit at coefficient i reads the rational-circle probe at T^(b-i).
The map is used only on elements killed by 2 and U. No identification
of the whole character target with a binary vector space is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace DotsCT.Volume
open AstraTame PowerSeries Matrix DotsCT.Wing DotsCT.Glue DotsCT.Nine
open scoped Classical

def μ : ZMod 2 →+ Dual.Circle :=
  ZMod.lift 2 ⟨{
    toFun n := n • Transverse.bit 1
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b _ },by
      change ((2:ℕ):ℤ) • Transverse.bit 1=0
      rw [Transverse.modulus]
      norm_num⟩

theorem μ_int (n : ℤ) : μ n=n • Transverse.bit 1 :=
  by simp only [μ,ZMod.lift_coe,AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem μ_injective : Function.Injective μ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hh : μ (x.val:ℤ)=0 := by rw [Int.cast_natCast,ZMod.natCast_zmod_val,hx]
  rw [μ_int,Transverse.modulus,pow_one] at hh
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val:ℤ) 2).mpr hh
  rwa [Int.cast_natCast,ZMod.natCast_zmod_val] at h

theorem μ_range (c : Dual.Circle) (h : (2:ℕ) • c=0) :
    μ (Function.invFun μ c)=c := by
  obtain ⟨a,h⟩ := Dual.circle_generator (by decide : 0<2) c h
  apply Function.invFun_eq
  refine ⟨((a:ℤ):ZMod 2),?_⟩
  rw [μ_int,natCast_zsmul]
  exact h

variable {M J Z : Type} [AddCommGroup M] (D : Datum M) (L : J → Dual.Char M)

def word (x : M) (j : J) : PS := PowerSeries.mk
  (fun i => Function.invFun μ (L j ((D.T^(D.b-i)) x)))

theorem word_coeff (x : M) (h₂ : (2:ℕ) • x=0) (j : J) (i : ℕ) :
    μ (coeff i (word D L x j))=L j ((D.T^(D.b-i)) x) := by
  rw [word,coeff_mk,μ_range]
  rw [←map_nsmul,←map_nsmul,h₂,map_zero,map_zero]

theorem reads (hs : Wing.Sees D L) {x y : M}
    (hx : (2:ℕ) • x=0) (hy : (2:ℕ) • y=0)
    (hu : D.U x=0) (hv : D.U y=0)
    (h : ∀ i, X^(D.b+1)∣(word D L x-word D L y) i) : x=y := by
  apply Dual.probes_injective _ _ (Wing.sees_t D L hs) D.killed D.tzero
  funext q
  obtain ⟨⟨i,⟨j,hj⟩⟩,⟨t,ht⟩⟩ := q
  change L i ((D.U^j) ((D.T^t) x))=L i ((D.U^j) ((D.T^t) y))
  rw [←mul_apply_eq_comp,←mul_apply_eq_comp,←((D.swap.pow_left t).pow_right j).eq,
    mul_apply_eq_comp,mul_apply_eq_comp]
  cases j with
  | zero =>
    have ha := X_pow_dvd_iff.mp (h i) (D.b-t) (by omega)
    rw [Pi.sub_apply,map_sub,sub_eq_zero] at ha
    have hh := congrArg μ ha
    rw [word_coeff _ _ x hx,word_coeff _ _ y hy,Nat.sub_sub_self (Nat.le_of_lt_succ ht)] at hh
    rw [pow_zero];exact hh
  | succ j =>
    rw [pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,hu,hv,map_zero,map_zero]

theorem finite [Fintype J] (hs : Wing.Sees D L) (f : Z → M) (hi : Function.Injective f)
    (h₂ : ∀ z, (2:ℕ) • f z=0) (hu : ∀ z, D.U (f z)=0) : Finite Z := by
  let v (z : Z) (j : J) (i : Fin (D.b+1)) := coeff i.val (word D L (f z) j)
  apply Finite.of_injective v
  intro x y h
  refine hi (reads D L hs (h₂ _) (h₂ _) (hu _) (hu _) (fun j => X_pow_dvd_iff.mpr ?_))
  intro i hb
  rw [Pi.sub_apply,map_sub]
  exact sub_eq_zero.mpr (congrFun (congrFun h j) ⟨i,hb⟩)

theorem digit_two (x : M) (w : ℤ_[2]) (hx : (2:ℕ) • x=0) :
    digitAct D x w=(PadicInt.toZMod w).val • x := by
  have hv : ((2:ℕ):ℤ_[2]) ∣ w-(PadicInt.toZMod w).val := by
    rw [←PadicInt.norm_lt_one_iff_dvd,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
      ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨z,hz⟩ := hv
  norm_num only [Nat.cast_ofNat] at hz
  rw [←digitAct_nat,←sub_eq_zero,←map_sub,hz,two_mul,map_add,←two_smul ℕ,
    digitAct_val,smul_comm,hx,smul_zero]

def residue : Sheet →+* PS := under.comp edge

theorem paired_bits (l : Dual.Char M) (x : M) (h₂ : (2:ℕ) • x=0)
    (hu : D.U x=0) (w : Sheet) :
    paired D l x w=∑ i∈Finset.range (D.b+1),
      (coeff i (residue w)).val • l ((D.T^i) x) := by
  change (∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i w))))=_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · have hx : (2:ℕ) • ((D.T^i) x)=0 := by rw [←map_nsmul,h₂,map_zero]
    rw [pow_zero,coeff_zero_eq_constantCoeff]
    change l (digitAct D ((D.T^i) x) _)=_
    rw [digit_two _ _ _ hx,map_nsmul,residue,RingHom.comp_apply,under,edge,coeff_map,coeff_map]
  intro j _ hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have he : D.U ((D.T^i) x)=0 := by
    rw [←mul_apply_eq_comp,←(D.swap.pow_left i).eq,mul_apply_eq_comp,hu,map_zero]
  rw [pow_succ,mul_apply_eq_comp,he,map_zero,digitAct_val,smul_zero,map_zero]

theorem paired_word (w : Sheet) (j : J) (x : M)
    (h₂ : (2:ℕ) • x=0) (hu : D.U x=0) :
    μ (coeff D.b (residue w * word D L x j))=paired D (L j) x w := by
  rw [paired_bits _ _ _ h₂ hu,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coeff i (residue w)*coeff k (word D L x j)),map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have he := word_coeff D L x h₂ j (D.b-i)
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ hi)] at he
  rw [←he,←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

variable [Fintype J]

theorem row_word (w : J → Sheet) (x : M)
    (h₂ : (2:ℕ) • x=0) (hu : D.U x=0) :
    μ (coeff D.b ((fun j => residue (w j)) ⬝ᵥ word D L x))=row D L w x := by
  rw [dotProduct,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => paired_word D L (w j) j x h₂ hu)

theorem row_zero (w : J → Sheet) (x : M)
    (h₂ : (2:ℕ) • x=0) (hu : D.U x=0)
    (hw : ∀ y, row D L w y=0) :
    X^(D.b+1) ∣ (fun j => residue (w j)) ⬝ᵥ word D L x := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  let v : J → Sheet := fun j => X^(D.b-i) * w j
  have h : row D L v x = row D L w ((D.T^(D.b-i)) x) := by
    change (∑ j, paired D (L j) x (X^(D.b-i)*w j)) =
      ∑ j, paired D (L j) ((D.T^(D.b-i)) x) (w j)
    simp only [paired_pow]
  have hz := (row_word D L v x h₂ hu).trans (h.trans (hw _))
  have hx : residue X=X := by simp [residue,under,edge]
  have eq : (fun j => residue (v j)) = (X:PS)^(D.b-i) • (fun j => residue (w j)) := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    simp only [v,map_mul,map_pow,hx]
  rw [eq,smul_dotProduct,smul_eq_mul] at hz
  have hk (f : PS) : coeff D.b (X^(D.b-i)*f)=coeff i f := by
    have hk := coeff_X_pow_mul f (D.b-i) i
    rwa [show i+(D.b-i)=D.b by omega] at hk
  rw [hk] at hz
  exact μ_injective (hz.trans (map_zero μ).symm)

variable [DecidableEq J]

theorem bound (hs : Wing.Sees D L) (f : Z → M) (hi : Function.Injective f)
    (h₂ : ∀ z, (2:ℕ) • f z=0) (hu : ∀ z, D.U (f z)=0)
    {e : ℕ} (hc : 2^e ≤ Nat.card Z)
    (R : Matrix J J Sheet) (hr : ∀ i y, row D L (R i) y=0) :
    X^e ∣ under (edge R.det) := by
  let : Finite Z := finite D L hs f hi h₂ hu
  let := Fintype.ofFinite Z
  change X^e ∣ residue R.det
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have h (x : Z) (j : J) : X^(D.b+1) ∣ (R.map residue *ᵥ word D L (f x)) j :=
    row_zero D L _ _ (h₂ x) (hu x) (hr j)
  rw [Nat.card_eq_fintype_card] at hc
  apply determinant (r:=D.b) _ e (fun z => word D L (f z)) hc
  · exact fun x y hxy => hi (reads D L hs (h₂ x) (h₂ y) (hu x) (hu y) hxy)
  intro x y j
  rw [Matrix.mulVec_sub,Pi.sub_apply]
  exact dvd_sub (h x j) (h y j)

end DotsCT.Volume
#print axioms DotsCT.Volume.μ_injective
#print axioms DotsCT.Volume.reads
#print axioms DotsCT.Volume.finite
#print axioms DotsCT.Volume.paired_bits
#print axioms DotsCT.Volume.paired_word
#print axioms DotsCT.Volume.row_zero
#print axioms DotsCT.Volume.bound
end