import DotsBranch

/-! Explicit finite-layer bound for a putative 2-infinity Selmer receiver.
Only arithmetic comparison with the actual 2-infinity object remains an
input; #S[2^n] ≤ 2^n is proved for every level simultaneously. -/
namespace DotsCurve
open DotsCover
variable {S : Type*} [AddCommGroup S]

abbrev layer (S : Type*) [AddCommGroup S] (n : ℕ) :=
  (nsmulAddMonoidHom (2^n) : S →+ S).ker

def layerDown (S : Type*) [AddCommGroup S] (n : ℕ) : layer S (n+1) →+ layer S n where
  toFun x := ⟨(2:ℕ) • x.val,by
    change (2:ℕ)^n • ((2:ℕ) • x.val)=0
    rw [← mul_smul,← pow_succ]
    exact x.property⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)

theorem down_kernel_card (S : Type*) [AddCommGroup S] (n : ℕ) :
    Nat.card (layerDown S n).ker = Nat.card (byTwo S).ker := by
  let f : (layerDown S n).ker → (byTwo S).ker := fun x =>
    ⟨x.val.val,congrArg Subtype.val (show layerDown S n x.val=0 from x.property)⟩
  refine Nat.card_eq_of_bijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (byTwo S).ker => z.val) h))
  intro x
  have hx : (2:ℕ) • x.val = 0 := x.property
  have ht : (2:ℕ)^(n+1) • x.val=0 := by rw [pow_succ,mul_smul,hx,smul_zero]
  exact ⟨⟨⟨x.val,ht⟩,Subtype.ext hx⟩,rfl⟩

theorem layer_growth (S : Type*) [AddCommGroup S] [Finite (byTwo S).ker] (n : ℕ) :
    Finite (layer S n) ∧ Nat.card (layer S n) ≤ (Nat.card (byTwo S).ker)^n := by
  induction n with
  | zero =>
    have hh : layer S 0=⊥ := by ext x;change (2:ℕ)^0 • x=0 ↔ x=0;simp
    rw [hh]
    exact ⟨inferInstance,by simp⟩
  | succ n ih =>
    obtain ⟨ht,hi⟩ := ih
    let f := layerDown S n
    have hk : Nat.card f.ker=Nat.card (byTwo S).ker := down_kernel_card _ _
    have hfin : Finite f.ker := Nat.finite_of_card_ne_zero (hk.trans_ne Nat.card_pos.ne')
    let _ := Fintype.ofFinite (layer S n)
    let _ := Fintype.ofFinite f.ker
    let _ := AddGroup.fintypeOfKerOfCodom f
    refine ⟨inferInstance,?_⟩
    have hr := Nat.card_le_card_of_injective (Subtype.val : f.range → layer S n)
      Subtype.val_injective
    rw [← f.ker.index_mul_card,AddSubgroup.index_ker,hk,pow_succ]
    exact Nat.mul_le_mul_right _ (hr.trans hi)

variable {m : ℚ} {hm : m≠0} {hl : m≠1}

theorem control_at_two [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (f : LocalClasses m hm hl →+ S) (hk : (torsionKummer hm hl).range≤f.ker)
    (hr : f.range=(byTwo S).ker) :
    Finite (byTwo S).ker ∧ Nat.card (byTwo S).ker≤2 := by
  rw [← hr]
  refine ⟨Finite.of_surjective _ f.rangeRestrict_surjective,?_⟩
  have hi := Nat.card_le_card_of_injective (AddSubgroup.inclusion hk)
    (AddSubgroup.inclusion_injective hk)
  rw [torsion_image_card hm hl hms hls] at hi
  have h : Nat.card f.range * Nat.card f.ker≤8 := by
    rw [← AddSubgroup.index_ker,AddSubgroup.index_mul_card]
    exact h8
  have hx := (Nat.mul_le_mul_left (Nat.card f.range) hi).trans h
  omega

theorem control_layers [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (f : LocalClasses m hm hl →+ S) (hk : (torsionKummer hm hl).range≤f.ker)
    (hr : f.range=(byTwo S).ker) (n : ℕ) :
    Finite (layer S n) ∧ Nat.card (layer S n)≤2^n := by
  obtain ⟨hf,hn⟩ := control_at_two h8 hms hls f hk hr
  obtain ⟨ht,hi⟩ := layer_growth S n
  exact ⟨ht,hi.trans (Nat.pow_le_pow_left hn n)⟩

theorem weighted_obstruction_growth [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8)
    (f : LocalClasses m hm hl →+ S) (hk : f.ker=(descentHom hm hl).range)
    (hr : f.range=(byTwo S).ker) (n : ℕ) :
    Finite (layer S n) ∧
      Nat.card (layer S n) * (2^Module.finrank ℤ (Points m))^n ≤ 2^n := by
  obtain ⟨g⟩ := defect_equiv_kernel f hk hr
  let _ := defect_finite hm hl
  let _ : Finite (byTwo S).ker := Finite.of_surjective g g.surjective
  obtain ⟨ht,hi⟩ := layer_growth S n
  have hz : Nat.card (byTwo S).ker * 2^Module.finrank ℤ (Points m) ≤ 2 := by
    rw [defect_card hm hl,Nat.card_congr g.toEquiv,mul_left_comm] at h8
    omega
  refine ⟨ht,(Nat.mul_le_mul_right _ hi).trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hz n

end DotsCurve
#print axioms DotsCurve.down_kernel_card
#print axioms DotsCurve.layer_growth
#print axioms DotsCurve.control_at_two
#print axioms DotsCurve.control_layers
#print axioms DotsCurve.weighted_obstruction_growth
