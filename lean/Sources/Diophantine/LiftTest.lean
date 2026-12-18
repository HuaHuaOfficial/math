import DotsStageProjection

/-! A precise lift test for the actual Pontryagin corank.
The same non-branch class is used at every level. No comparison theorem,
Cassels–Tate pairing or existence of the lifts is postulated. -/
noncomputable section
namespace DotsCurve
open AstraSelmer AddCommGroup
open scoped Classical
variable {K : ℕ} {ε m : ℚ} {n : ℕ}

theorem finite_primary_bound {S : Type} [AddCommGroup S] [Finite S] (h : TwoPrimary S) :
    ∃ k : ℕ, ∀ z : S, (2:ℕ)^k • z=0 := by
  let _ := Fintype.ofFinite S
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun z => killed_later
    (Finset.le_sup (f:=k) (Finset.mem_univ z)) (hk z)⟩

theorem dyadic_div (u : Dyadic) (k : ℕ) : ∃ v : Dyadic, (2:ℕ)^k • v=u := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨dyadicClass (x/2^k),?_⟩
  change (2:ℕ)^k • dyadicClass (x/2^k)=dyadicClass x
  rw [dyadic_nsmul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  field_simp

theorem actual_rank_infinite (s : Sample K ε m) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 ↔ Infinite (SelInf m) := by
  obtain ⟨-,-,⟨r,hr⟩,hle⟩ := sample_actual_corank s
  have h := (charactersToContinuous (selmer_primary m)).finrank_eq.trans
    (corank_eq_continuous s hr)
  rw [h]
  constructor
  · exact fun he => corank_positive_infinite hr (he.symm ▸ Nat.one_pos)
  intro hi
  have hn : r≠0 := fun hz => hi.not_finite
    (finite_iff_corank_zero.mpr (show Corank (SelInf m) 0 by rwa [←hz]))
  exact le_antisymm (hle _ hr) (Nat.pos_of_ne_zero hn)

theorem stage_nonbranch (s : Sample K ε m) :
    ∃ x : SelStage m 1, atSelmer m 1 x≠0 := by
  obtain ⟨hp,hq,-⟩ := s.gates
  have h := (sample_actual_corank s).1
  let _ := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
  let _ : Nontrivial (byTwo (SelInf m)).ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [h];decide)
  obtain ⟨z,hz⟩ := exists_ne (0 : (byTwo (SelInf m)).ker)
  obtain ⟨x,hx⟩ := (atSelmer_image (n:=1) hp.ne' hq.ne z.val).mpr (by
    rw [pow_one];exact z.property)
  exact ⟨x,fun he => hz (Subtype.ext (hx.symm.trans he))⟩

theorem lowerSel_surjective_of_infinite (s : Sample K ε m) (hi : Infinite (SelInf m))
    (n k : ℕ) : Function.Surjective (lowerSel m n k) := by
  obtain ⟨hp,hq,-,hm,hl,-⟩ := s.gates
  obtain ⟨e⟩ := (sample_actual_corank s).2.1.resolve_left hi.not_finite
  intro x
  apply (lowerSel_lift hp.ne' hq.ne hm hl k x).mpr
  obtain ⟨v,hv⟩ := dyadic_div (e (atSelmer m n x)) k
  exact ⟨e.symm v,e.injective (by rw [map_nsmul,e.apply_symm_apply,hv])⟩

theorem rank_lift_iff (s : Sample K ε m) (x : SelStage m n) (hx : atSelmer m n x≠0) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 ↔
      ∀ k : ℕ, x ∈ (lowerSel m n k).range := by
  rw [actual_rank_infinite s]
  constructor
  · exact fun hi k => lowerSel_surjective_of_infinite s hi n k x
  intro H
  constructor
  intro hf
  obtain ⟨k,hk⟩ := finite_primary_bound (selmer_primary m)
  obtain ⟨y,hy⟩ := H k
  exact hx ((congrArg (atSelmer m n) hy.symm).trans
    ((lowerSel_primary y).trans (hk _)))

theorem rank_surjective_iff (s : Sample K ε m) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 ↔
      ∀ n k : ℕ, Function.Surjective (lowerSel m n k) := by
  constructor
  · exact fun hr => lowerSel_surjective_of_infinite s ((actual_rank_infinite s).mp hr)
  intro h
  obtain ⟨x,hx⟩ := stage_nonbranch s
  exact (rank_lift_iff s x hx).mpr (fun k => h 1 k x)

end DotsCurve
#print axioms DotsCurve.actual_rank_infinite
#print axioms DotsCurve.stage_nonbranch
#print axioms DotsCurve.rank_lift_iff
#print axioms DotsCurve.rank_surjective_iff
