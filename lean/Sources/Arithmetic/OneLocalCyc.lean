import AstraOneInertiaImage

/-! The full two-adic cyclotomic character is onto at the inertia
of any one absolute place over 2. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

def fullLevel (n : ℕ) : GI →* (ZMod (2^n))ˣ :=
  (Units.map (digits n).toMonoidHom).comp cyc

theorem fullLevel_cont (n : ℕ) : Continuous (fullLevel n) := by
  refine continuous_of_open_subgroup _ (V:=(fullLevel n).ker) ?_ le_rfl
  have hc : Continuous (digits n) := shave_cont _
  have he : ((fullLevel n).ker : Set GI) =
      (fun x => digits n (cyc x).val) ⁻¹' {1} := by
    ext x
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [he]
  exact (isOpen_discrete _).preimage (hc.comp (Units.continuous_val.comp cyc_cont))

theorem fullLevel_power (n : ℕ) (g : GI) : fullLevel n g^(2^(n+1):ℕ)=1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (digits n (cyc g).val)^(2^(n+1):ℕ)=1
  rw [←map_pow,pow_succ' (2:ℕ) n,pow_mul]
  exact lower_unity (by omega : n≤n+3) (square_power _ _)

variable (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2]

theorem cyc_inertia_level (u : ℤ_[2]ˣ) (n : ℕ) :
    ∃ g : GI, InQ Q g ∧ digits n (cyc g).val=digits n u.val := by
  have ht : ∀ g ∈ OddInertia ⊤, fullLevel n g=1 := by
    rintro g ⟨_,p,_,hp,hg⟩
    rw [fullLevel,MonoidHom.comp_apply,cyc_trivial hp hg,map_one]
  obtain ⟨x,hx⟩ := cyc_level u n
  obtain ⟨g,hg,he⟩ := inertia_image Q (fullLevel n) (fullLevel_cont n) ht
    (n+1) (fullLevel_power n) x
  exact ⟨g,hg,(congrArg Units.val he).trans hx⟩

theorem cyc_at_inertia (u : ℤ_[2]ˣ) : ∃ g : GI, InQ Q g ∧ cyc g=u := by
  let H := localInertia Q (⊤:Subgroup GI)
  have : CompactSpace (⊤:Subgroup GI) := isCompact_iff_compactSpace.mp
    (show IsCompact (↑(⊤:Subgroup GI) : Set GI) from isCompact_univ)
  have : CompactSpace H := isCompact_iff_compactSpace.mp (inertia_closed Q ⊤).isCompact
  let f : H → ℤ_[2] := fun g => (cyc g.val.val).val
  have hc : Continuous f := Units.continuous_val.comp
    (cyc_cont.comp (continuous_subtype_val.comp continuous_subtype_val))
  have h : u.val ∈ closure (Set.range f) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
    obtain ⟨g,hg,hg'⟩ := cyc_inertia_level Q u n
    let x : H := ⟨⟨g,Subgroup.mem_top _⟩,hg⟩
    refine ⟨f x,⟨x,rfl⟩,lt_of_le_of_lt ?_ hn⟩
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
    exact hg'.symm
  rw [(isCompact_range hc).isClosed.closure_eq] at h
  obtain ⟨g,hg⟩ := h
  exact ⟨g.val.val,g.property,Units.ext hg⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.cyc_inertia_level
#print axioms G5.AstraOnePlace.cyc_at_inertia
