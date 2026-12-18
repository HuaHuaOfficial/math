import AstraHOne

/-!
# Compactness and torsion of the Weil–Châtelet group

A continuous cocycle has finite image.  The affine action of each Galois
element permutes that image, so the sum of the orbit supplies a boundary
annihilating the class.  No finiteness of the cohomology group is assumed.
-/
noncomputable section
namespace AstraSelmer
open Filter AddCommGroup
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {m : k}

theorem finite_image (f : ZOne m) : (Set.range f.val).Finite :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr (cocycle_locally_constant f)).range_finite

theorem primary_cocycle_iff (f : ZOne m) :
    f ∈ primaryComponent (ZOne m) 2 ↔ ∀ σ, f.val σ ∈ primaryComponent (Geom m) 2 := by
  simp only [mem_primaryComponent]
  constructor
  · rintro ⟨n,hn⟩ σ
    exact ⟨n,congrFun (congrArg Subtype.val hn) σ⟩
  intro hx
  let I := Set.range f.val
  have hf : Finite I := (finite_image f).to_subtype
  have h (x : I) : ∃ n : ℕ, (2:ℕ)^n • x.val = 0 := by
    obtain ⟨x,σ,rfl⟩ := x
    exact hx σ
  choose n hn using h
  obtain ⟨N,hN⟩ := (Set.finite_range n).exists_le
  refine ⟨N,Subtype.ext (funext fun σ => ?_)⟩
  let x : I := ⟨f.val σ,σ,rfl⟩
  have hle := hN (n x) ⟨x,rfl⟩
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 2 hle
  change (2:ℕ)^N • x.val = 0
  rw [hc,mul_comm,mul_smul,hn,smul_zero]

private def move (f : ZOne m) (σ : Γ k) (x : Set.range f.val) : Set.range f.val :=
  ⟨act m σ x.val + f.val σ,by
    obtain ⟨x,τ,rfl⟩ := x
    exact ⟨σ*τ,cocycle f σ τ⟩⟩

omit [CharZero k] in
private theorem move_val (f : ZOne m) (σ τ : Γ k) :
    move f σ ⟨f.val τ,τ,rfl⟩ = ⟨f.val (σ*τ),σ*τ,rfl⟩ := Subtype.ext (cocycle f σ τ).symm

private def movePerm (f : ZOne m) (σ : Γ k) : Equiv.Perm (Set.range f.val) where
  toFun := move f σ
  invFun := move f σ⁻¹
  left_inv := by
    rintro ⟨x,τ,rfl⟩
    rw [move_val,move_val]
    exact Subtype.ext (congrArg f.val (inv_mul_cancel_left σ τ))
  right_inv := by
    rintro ⟨x,τ,rfl⟩
    rw [move_val,move_val]
    exact Subtype.ext (congrArg f.val (mul_inv_cancel_left σ τ))

theorem cohomology_torsion (x : HOne m) : IsOfFinAddOrder x := by
  obtain ⟨f,rfl⟩ := cl_surjective x
  let I := Set.range f.val
  let _ : Fintype I := (finite_image f).fintype
  have hI : Nonempty I := ⟨⟨f.val 1,1,rfl⟩⟩
  let S : Geom m := ∑ a : I, a.val
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Fintype.card I,Fintype.card_pos,?_⟩
  rw [←map_nsmul,cl_zero_iff]
  refine ⟨-S,fun σ => ?_⟩
  have he := Equiv.sum_comp (movePerm f σ) (fun a : I => a.val)
  change (∑ a : I, ((actHom m σ) a.val + f.val σ)) = S at he
  rw [Finset.sum_add_distrib,←map_sum,Finset.sum_const,Finset.card_univ] at he
  change act m σ S + Fintype.card I • f.val σ = S at he
  change act m σ (-S) - -S = Fintype.card I • f.val σ
  rw [act_neg,sub_neg_eq_add,neg_add_eq_sub]
  exact (eq_sub_of_add_eq' he).symm

end AstraSelmer
#print axioms AstraSelmer.primary_cocycle_iff
#print axioms AstraSelmer.cohomology_torsion
