import DotsModTwo

/-! Actual height descent. Finite split classes give finite generation of the
rational points, without a rank assumption. The free quotient contributes
a factor of two to the weak Mordell-Weil quotient per free generator. -/
namespace DotsCurve
open DotsCover WeierstrassCurve Height
variable {m : ℚ}

theorem finite_mod_two (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    Finite (ModTwo m) :=
  Finite.of_injective _ (descent_injective hm hl)

theorem mordell_weil (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    AddGroup.FG (Points m) := by
  let _ : (E m).IsElliptic := elliptic hm hl
  let _ : Finite (ModTwo m) := finite_mod_two hm hl
  have hi : (doubled m).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨C,h⟩ := Affine.approx_parallelogram_law (E m)
  refine AddCommGroup.fg_of_descent' hi (fun P => ?_) h
  rw [Affine.Point.naiveHeight_eq_logHeight]
  exact logHeight_nonneg _

section Abelian
variable {G : Type*} [AddCommGroup G]
open AddCommGroup AddSubgroup

abbrev byTwo (G : Type*) [AddCommGroup G] : G →+ G := nsmulAddMonoidHom 2
abbrev freePart (G : Type*) [AddCommGroup G] := G ⧸ torsion G

private theorem finite_two_index [Finite G] :
    (byTwo G).range.index = Nat.card (byTwo G).ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (byTwo G).range))
  rw [index_mul_card,mul_comm,← index_ker,index_mul_card]

private theorem free_two_index [AddGroup.FG G] :
    (torsion G ⊔ (byTwo G).range).index = 2^Module.finrank ℤ (freePart G) := by
  let f := QuotientAddGroup.mk' (torsion G)
  have hf : Function.Surjective f := QuotientAddGroup.mk'_surjective _
  have hker : f.ker=torsion G := QuotientAddGroup.ker_mk' _
  have hmap : (byTwo G).range.map f=(byTwo (freePart G)).range := by
    ext x
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨f z,(map_nsmul f 2 z).symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hf y
    exact ⟨byTwo G z,⟨z,rfl⟩,map_nsmul f 2 z⟩
  have hh := comap_map_eq f (byTwo G).range
  rw [hker] at hh
  rw [sup_comm,← hh,index_comap_of_surjective _ hf,hmap]
  exact index_range_nsmul _ _

private theorem torsion_two_index [Finite (torsion G)] :
    (byTwo G).range.relIndex (torsion G) = Nat.card (byTwo (torsion G)).ker := by
  have hh : (byTwo G).range.addSubgroupOf (torsion G)=(byTwo (torsion G)).range := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy⟩ : ∃ y : G, (2:ℕ) • y = x.val := h
      have hz : IsOfFinAddOrder ((2:ℕ) • y) := hy.symm ▸ (mem_torsion _).mp x.property
      exact ⟨⟨y,(mem_torsion _).mpr (hz.of_nsmul (by decide))⟩,Subtype.ext hy⟩
    rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  rw [relIndex,hh,finite_two_index]

private theorem torsion_kernel :
    Nat.card (byTwo (torsion G)).ker = Nat.card (byTwo G).ker := by
  let f : (byTwo (torsion G)).ker → (byTwo G).ker := fun x =>
    ⟨x.val.val,congrArg Subtype.val (show byTwo (torsion G) x.val=0 from x.property)⟩
  refine Nat.card_eq_of_bijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (byTwo G).ker => z.val) h)),?_⟩
  intro x
  have h : (2:ℕ) • x.val = 0 := x.property
  have h' : IsOfFinAddOrder ((2:ℕ) • x.val) := by rw [h];exact (mem_torsion _).mp (torsion G).zero_mem
  exact ⟨⟨⟨x.val,(mem_torsion _).mpr (h'.of_nsmul (by decide))⟩,Subtype.ext h⟩,rfl⟩

theorem free_rank : Module.finrank ℤ (freePart G) = Module.finrank ℤ G :=
  finrank_quotient_torsion_eq (M := G)

theorem two_index [AddGroup.FG G] [Finite (torsion G)] :
    (byTwo G).range.index =
      Nat.card (byTwo G).ker * 2^Module.finrank ℤ G := by
  rw [← relIndex_mul_index (show (byTwo G).range ≤ torsion G ⊔ (byTwo G).range from le_sup_right),
    relIndex_sup_right,torsion_two_index,free_two_index,torsion_kernel,free_rank]

end Abelian
end DotsCurve
#print axioms DotsCurve.finite_mod_two
#print axioms DotsCurve.mordell_weil
#print axioms DotsCurve.two_index
