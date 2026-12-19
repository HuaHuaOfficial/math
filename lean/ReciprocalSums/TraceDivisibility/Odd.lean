import ReciprocalSums.TraceDivisibility.Height

/-! The genuine cokernel of point extension has no free part. We
only need the quotient by torsion, not finiteness of a Selmer group. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open AddCommGroup AddSubgroup
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

omit hP in
lemma torsion_of_double {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (h : ∀ x : G, ∃ y, (2:ℕ) • y=x) (x : G) : IsOfFinAddOrder x := by
  let π := QuotientAddGroup.mk' (torsion G)
  have ht : (byTwo (freePart G)).range=⊤ := by
    apply eq_top_iff.mpr
    intro a _
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v,hv⟩ := h u
    exact ⟨π v,(map_nsmul π _ v).symm.trans (congrArg π hv)⟩
  have hi := (index_eq_one (H:=(byTwo (freePart G)).range)).mpr ht
  rw [byTwo,index_range_nsmul] at hi
  have hn : Module.finrank ℤ (freePart G)=0 := by
    by_contra! he
    exact (one_lt_pow₀ (by decide : (1:ℕ)<2) he).ne' hi
  apply (mem_torsion x).mp
  apply (QuotientAddGroup.eq_zero_iff x).mp
  by_contra h'
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr
    (show ∃ z : freePart G,z≠0 from ⟨π x,h'⟩)).ne' hn

abbrev coker (m : ℚ) (χ : Quad ℚ) :=
  Points (fieldParam χ m) ⧸ (extend χ m).range

theorem odd_multiple (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (P : Points (fieldParam χ m)) :
    ∃ d : ℕ, Odd d ∧ d • P ∈ (extend χ m).range := by
  let : AddGroup.FG (Points (fieldParam χ m)) := cut_fg s h hd
  let π := QuotientAddGroup.mk' (extend χ m).range
  have ht : ∀ x : coker m χ, ∃ y, (2:ℕ) • y=x := by
    intro x
    obtain ⟨U,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨T,V,hV⟩ := dyadic_onto s h hd 1 U
    have hπ : π (extend χ m T)=0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨T,rfl⟩
    refine ⟨π V,?_⟩
    change _=π U
    rw [hV,map_add,hπ,pow_one,zero_add,map_nsmul]
  obtain ⟨k,hk,he⟩ := (torsion_of_double ht (π P)).exists_nsmul_eq_zero
  obtain ⟨n,d,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  rw [←map_nsmul,mul_smul] at he
  exact ⟨d,ho,rational_root s h hd (d • P) n ((QuotientAddGroup.eq_zero_iff _).mp he)⟩

end ReciprocalSums.TraceDivisibility
