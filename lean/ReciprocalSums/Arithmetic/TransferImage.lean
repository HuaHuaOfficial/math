import ReciprocalSums.Arithmetic.TransferDeep

/-! The actual permutation representation on J[2^∞] is not virtually solvable. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer
open scoped Classical
variable {K : ℕ} {m ε : ℚ}

abbrev Dyadic (m : ℚ) :=
  { x : ReciprocalSums.SelmerCompanions.Geom m (-1) // ∃ k : ℕ, (2^k:ℕ) • x = 0 }

def jAction (m : ℚ) (σ : Γ ℚ) : ReciprocalSums.SelmerCompanions.Geom m (-1) →+ ReciprocalSums.SelmerCompanions.Geom m (-1) where
  toFun := ReciprocalSums.SelmerCompanions.act m (-1) σ
  map_zero' := rfl
  map_add' := ReciprocalSums.SelmerCompanions.act_add σ

def atTorsion (m : ℚ) (σ : Γ ℚ) (x : Dyadic m) : Dyadic m :=
  ⟨jAction m σ x.val, by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,by rw [← map_nsmul,hk,map_zero]⟩⟩

theorem act_pair (m : ℚ) (σ τ : Γ ℚ) (x : Dyadic m) :
    atTorsion m (σ*τ) x=atTorsion m σ (atTorsion m τ x) :=
  Subtype.ext (ReciprocalSums.SelmerCompanions.act_mul σ τ x.val)

theorem act_id (m : ℚ) (x : Dyadic m) : atTorsion m 1 x=x :=
  Subtype.ext (ReciprocalSums.SelmerCompanions.act_one x.val)

def jPerm (m : ℚ) : Γ ℚ →* Equiv.Perm (Dyadic m) where
  toFun σ := {
    toFun := atTorsion m σ
    invFun := atTorsion m σ⁻¹
    left_inv := by intro x; rw [← act_pair,inv_mul_cancel,act_id]
    right_inv := by intro x; rw [← act_pair,mul_inv_cancel,act_id] }
  map_one' := Equiv.Perm.ext (act_id m)
  map_mul' σ τ := Equiv.Perm.ext (act_pair m σ τ)

theorem derived_map {G L : Type*} [Group G] [Group L] (φ : G →* L) (n : ℕ) :
    (Subgroup.derivedSeries G n).map φ ≤ Subgroup.derivedSeries L n := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero L]; exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ,Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem image_nontrivial {G L : Type*} [Group G] [Group L] (φ : G →* L)
    (h : ∀ n : ℕ, ∃ g ∈ Subgroup.derivedSeries G n, φ g ≠ 1) :
    ¬Group.IsSolvable φ.range := by
  rintro ⟨⟨n,hn⟩⟩
  obtain ⟨g,hg,he⟩ := h n
  have hg' := derived_map φ.rangeRestrict n (Subgroup.mem_map_of_mem _ hg)
  rw [hn,Subgroup.mem_bot] at hg'
  exact he (congrArg Subtype.val hg')

theorem sample_J_nonsolvable (h : Sample K ε m) (H : Subgroup (Γ ℚ)) [H.FiniteIndex] :
    ¬Group.IsSolvable ((jPerm m).comp H.subtype).range := by
  apply image_nontrivial
  intro n
  obtain ⟨z,hz,ha⟩ := sample_J_deep h H n
  obtain ⟨k,x,hx,hm⟩ := ha 1 (by decide)
  rw [pow_one] at hm
  refine ⟨z,hz,?_⟩
  intro he
  exact hm (congrArg (fun f : Equiv.Perm (Dyadic m) => (f ⟨x,k,hx⟩).val) he)

end ReciprocalSums.Transfer
