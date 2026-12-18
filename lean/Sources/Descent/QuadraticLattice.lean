import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

/-! The mod-square count for an exact sequence with a full-rank
lattice as quotient. In particular no basis of S-units is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Tower.Binary.Lattice
open NumberField Module
open scoped Classical

variable {A B C:Type} [CommGroup A] [CommGroup B] [CommGroup C]
abbrev powers (A:Type) [CommGroup A] (n:ℕ) := (powMonoidHom n:A→*A).range
abbrev size (A:Type) [CommGroup A] := (powers A 2).index

variable [Module.Free ℤ (Additive C)] [Module.Finite ℤ (Additive C)]

theorem index (n:ℕ) :
    (powers C n).index=n^finrank ℤ (Additive C) :=by
  rw [←Subgroup.index_toAddSubgroup]
  exact AddSubgroup.index_range_nsmul (Additive C) n

omit [Module.Finite ℤ (Additive C)] in
theorem no_two : Function.Injective (powMonoidHom 2:C→*C) :=by
  intro x y he
  have h:Additive.ofMul x=Additive.ofMul y:=
    AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree
      (M:=Additive C) (n:=2) (by decide) he
  exact congrArg Additive.toMul h

theorem rel (I:Subgroup C) (hi:I.index≠0) :
    (I.map (powMonoidHom 2)).relIndex I=2^finrank ℤ (Additive C):=by
  have h:I.map (powMonoidHom 2)≤I:=by
    rintro _ ⟨x,hx,rfl⟩
    exact I.pow_mem hx _
  apply mul_right_cancel₀ hi
  rw [Subgroup.relIndex_mul_index h,Subgroup.index_map,
    (MonoidHom.ker_eq_bot_iff _).mpr no_two,sup_bot_eq,←index,mul_comm]

theorem exact_size (f:A→*B) (g:B→*C) (hf:Function.Injective f)
    (h:f.range=g.ker) (hg:g.range.index≠0) :
    size B=size A*2^finrank ℤ (Additive C):=by
  have hp:(powers B 2).comap f=powers A 2:=by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      have he:y^2=f x:=hy
      have hv:y∈f.range:=by
        rw [h,MonoidHom.mem_ker]
        apply no_two
        rw [map_one,powMonoidHom_apply,←map_pow,he]
        exact MonoidHom.mem_ker.mp (h ▸ (show f x∈f.range from ⟨x,rfl⟩))
      obtain ⟨z,rfl⟩:=hv
      exact ⟨z,hf ((map_pow f z _).trans he)⟩
    rintro ⟨y,rfl⟩
    exact ⟨f y,(map_pow f y _).symm⟩
  have he:(powers B 2).map g=g.range.map (powMonoidHom 2):=by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨g x,⟨x,rfl⟩,(map_pow g x _).symm⟩
    rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x^2,⟨x,rfl⟩,map_pow g x _⟩
  unfold size
  rw [←Subgroup.relIndex_mul_index
    (show powers B 2≤powers B 2⊔g.ker from le_sup_left),
    Subgroup.relIndex_sup_left,←Subgroup.comap_map_eq,
    Subgroup.index_comap,he,rel _ hg,←h,←Subgroup.index_comap,hp]

theorem quotient_size (t:Subgroup B) [Finite t] [IsCyclic t]
    [Module.Free ℤ (Additive (B ⧸ t))] [Module.Finite ℤ (Additive (B ⧸ t))]
    (he:Even (Nat.card t)) :
    size B=2*2^finrank ℤ (Additive (B ⧸ t)):=by
  have hk:t.subtype.range=(QuotientGroup.mk' t).ker:=by
    rw [Subgroup.range_subtype,QuotientGroup.ker_mk']
  have hu:(QuotientGroup.mk' t).range.index≠0:=by
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective t),Subgroup.index_top]
    decide
  have hs:size t=2:=(IsCyclic.index_powMonoidHom_range (G:=t) 2).trans
    (Nat.gcd_eq_right (even_iff_two_dvd.mp he))
  exact (exact_size t.subtype (QuotientGroup.mk' t) t.subtype_injective hk hu).trans
    (congrArg (· * 2^finrank ℤ (Additive (B ⧸ t))) hs)

theorem units (K:Type) [Field K] [NumberField K] :
    size (𝓞 K)ˣ=2^Fintype.card (InfinitePlace K) :=by
  have ht:0<Fintype.card (InfinitePlace K):=Fintype.card_pos
  refine (quotient_size (NumberField.Units.torsion K)
    (NumberField.Units.even_torsionOrder K)).trans ?_
  rw [NumberField.Units.finrank_modTorsion,NumberField.Units.rank,mul_comm,←pow_succ,
    Nat.sub_add_cancel ht]

#print axioms rel
#print axioms exact_size
#print axioms quotient_size
#print axioms units
end DotsCurve.Tower.Binary.Lattice
