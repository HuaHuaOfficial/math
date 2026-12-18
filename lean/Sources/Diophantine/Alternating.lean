import DotsDefect

/-! The algebraic part of the low-corank argument.  A single nonzero
element of order two in an abelian group is orthogonal to *all* torsion
elements under every alternating pairing.  Thus a finite ambient group
with a nondegenerate alternating pairing has no such lone element.
No arithmetic construction or finiteness of the ambient group is claimed. -/
namespace DotsCurve
open DotsCover
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem unique_nonzero {G : Type*} [Zero G] [Finite G]
    (h : Nat.card G≤2) {x y : G} (hx : x≠0) (hy : y≠0) : x=y := by
  classical
  let _ := Fintype.ofFinite G
  by_contra hne
  have h0 : (0:G)∉({x,y}:Finset G) := by simp [Ne.symm hx,Ne.symm hy]
  have h1 : x∉({y}:Finset G) := by simp [hne]
  have he := Finset.card_le_univ ({0,x,y} : Finset G)
  rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,
    Finset.card_singleton,← Nat.card_eq_fintype_card] at he
  omega

theorem alternating_two_orthogonal [Finite (byTwo A).ker] (h2 : Nat.card (byTwo A).ker≤2)
    (e : A →+ A →+ B) (alt : ∀ x, e x x=0)
    {x y : A} (hx : (2:ℕ) • x=0) (hy : IsOfFinAddOrder y) :
    e x y=0 := by
  by_cases hx0 : x=0
  · rw [hx0,map_zero,AddMonoidHom.zero_apply]
  rcases Nat.even_or_odd (addOrderOf y) with ⟨n,hn⟩|⟨n,hn⟩
  · have hp := hy.addOrderOf_pos
    have hn0 := nsmul_ne_zero_of_lt_addOrderOf
      (show n≠0 by omega) (show n<addOrderOf y by omega)
    have hny : (2:ℕ) • (n • y) = 0 := by
      rw [← mul_smul,two_mul,← hn,addOrderOf_nsmul_eq_zero]
    let u : (byTwo A).ker := ⟨x,hx⟩
    let v : (byTwo A).ker := ⟨n • y,hny⟩
    have he : u=v := unique_nonzero h2
      (fun hz => hx0 (congrArg (fun z : (byTwo A).ker => z.val) hz))
      (fun hz => hn0 (congrArg (fun z : (byTwo A).ker => z.val) hz))
    have hxy : x=n • y := congrArg Subtype.val he
    rw [hxy,map_nsmul,AddMonoidHom.nsmul_apply,alt,smul_zero]
  have hxy : (2:ℕ) • e x y = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hx,map_zero,AddMonoidHom.zero_apply]
  have he := congrArg (e x) (addOrderOf_nsmul_eq_zero y)
  rw [map_nsmul,map_zero,hn,add_smul,one_smul,mul_comm 2 n,mul_smul,hxy,
    smul_zero,zero_add] at he
  exact he

theorem alternating_no_lone_two [Finite A] (h2 : Nat.card (byTwo A).ker≤2)
    (e : A →+ A →+ B) (alt : ∀ x, e x x=0)
    (nd : ∀ x, (∀ y, e x y=0) → x=0) :
    Subsingleton (byTwo A).ker := by
  have hz (x : (byTwo A).ker) : x.val=0 :=
    nd x.val (fun y => alternating_two_orthogonal h2 e alt x.property
      (isOfFinAddOrder_of_finite y))
  exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩

section Actual
variable {m : ℚ} {hm : m≠0} {hl : m≠1}

theorem defect_equiv_kernel (f : LocalClasses m hm hl →+ A)
    (hk : f.ker=(descentHom hm hl).range) (hr : f.range=(byTwo A).ker) :
    Nonempty (Defect hm hl ≃+ (byTwo A).ker) := by
  unfold Defect
  rw [← hk,← hr]
  exact ⟨QuotientAddGroup.quotientKerEquivRange f⟩

theorem split_of_perfect_pair [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8)
    [Finite A] (f : LocalClasses m hm hl →+ A)
    (hk : f.ker=(descentHom hm hl).range) (hr : f.range=(byTwo A).ker)
    (e : A →+ A →+ B) (alt : ∀ x, e x x=0)
    (nd : ∀ x, (∀ y, e x y=0) → x=0) : SplitHasse m := by
  obtain ⟨g⟩ := defect_equiv_kernel f hk hr
  have h2 := (Nat.card_congr g.toEquiv).symm.le.trans (defect_le_two hm hl h8)
  have hsub := alternating_no_lone_two h2 e alt nd
  exact (split_iff_defect_trivial hm hl).mpr
    ⟨fun x y => g.injective (hsub.elim _ _)⟩

theorem rank_of_perfect_pair [Finite (Classes m)] (h8 : Nat.card (Classes m)=8)
    [Finite A] (f : LocalClasses m hm hl →+ A)
    (hk : f.ker=(descentHom hm hl).range) (hr : f.range=(byTwo A).ker)
    (e : A →+ A →+ B) (alt : ∀ x, e x x=0)
    (nd : ∀ x, (∀ y, e x y=0) → x=0) :
    Module.finrank ℤ (Points m)=1 := by
  have hu := rank_at_most_one hm hl h8.le
  have hp := (split_iff_rank hm hl h8).mp (split_of_perfect_pair h8.le f hk hr e alt nd)
  omega

end Actual
end DotsCurve
#print axioms DotsCurve.alternating_two_orthogonal
#print axioms DotsCurve.alternating_no_lone_two
#print axioms DotsCurve.defect_equiv_kernel
#print axioms DotsCurve.split_of_perfect_pair
#print axioms DotsCurve.rank_of_perfect_pair
