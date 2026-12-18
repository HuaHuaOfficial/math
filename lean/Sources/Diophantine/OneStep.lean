import DotsLiftTest
import DotsNegativeStage

/-! On actual samples, testing a whole first-level Selmer group
only requires the affine translate by the four branch classes.
The higher layers use the same base element, not unrelated tests. -/
noncomputable section
namespace DotsCurve
open AstraSelmer DotsCover
open scoped Classical
variable {K : ℕ} {ε m c : ℚ} {n : ℕ}

theorem lowerSel_same (x : SelStage m n) : lowerSel m n 0 x=x := by
  apply Subtype.ext
  change lowerH m n 0 x.val=x.val
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  rw [←hf]
  apply congrArg (finiteClass m n)
  apply Subtype.ext
  change (2:ℕ)^0 • f.val=f.val
  rw [pow_zero,one_smul]

theorem lowerSel_next (k : ℕ)
    (z : SelStage m ((n+k)+1)) :
    lowerSel m n (k+1) z=lowerSel m n k (lowerSel m (n+k) 1 z) := by
  apply Subtype.ext
  change lowerH m n (k+1) z.val=lowerH m n k (lowerH m (n+k) 1 z.val)
  obtain ⟨f,hf⟩ := finiteClass_surjective z.val
  rw [←hf]
  apply congrArg (finiteClass m n)
  apply Subtype.ext
  change (2:ℕ)^(k+1) • f.val=(2:ℕ)^k • ((2:ℕ)^1 • f.val)
  rw [pow_add,mul_smul]

theorem stage_affine_span (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    (x : SelStage m 1) (hx : atSelmer m 1 x≠0) (y : SelStage m 1) :
    ∃ T, y=stageBranch hm hl 1 T ∨ y=x+stageBranch hm hl 1 T := by
  obtain ⟨-,-,-,hms,hls,-⟩ := s.gates
  have h2 := (sample_actual_corank s).1
  let _ := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  by_cases hy : atSelmer m 1 y=0
  · obtain ⟨T,hT⟩ := (stage_kernel hm hl hms hls _ hy).1
    exact ⟨T,Or.inl hT.symm⟩
  have ht (z : SelStage m 1) : (2:ℕ) • atSelmer m 1 z=0 := by
    simpa using ((atSelmer_image hm hl (atSelmer m 1 z)).mp ⟨z,rfl⟩)
  have he : atSelmer m 1 (y-x)=0 := by
    let u : (byTwo (SelInf m)).ker := ⟨atSelmer m 1 x,ht x⟩
    let v : (byTwo (SelInf m)).ker := ⟨atSelmer m 1 y,ht y⟩
    have hu : u≠0 := fun e => hx (congrArg Subtype.val e)
    have hv : v≠0 := fun e => hy (congrArg Subtype.val e)
    have hh : v=u := by
      let _ := Fintype.ofFinite (byTwo (SelInf m)).ker
      by_contra h
      have h0 : (0:(byTwo (SelInf m)).ker)∉({v,u}:Finset _) :=
        by simp [Ne.symm hu,Ne.symm hv]
      have hd := Finset.card_le_univ ({0,v,u}:Finset (byTwo (SelInf m)).ker)
      rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem (by simpa using h),
        Finset.card_singleton,←Nat.card_eq_fintype_card,h2] at hd
      omega
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val hh
  obtain ⟨T,hT⟩ := (stage_kernel hm hl hms hls _ he).1
  exact ⟨T,Or.inr (by rw [hT,add_comm,sub_add_cancel])⟩

theorem stage_affine_test {B : Type*} [AddCommGroup B]
    (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    (x : SelStage m 1) (hx : atSelmer m 1 x≠0)
    (b : SelStage m 1 →+ B)
    (he : ∀ T, b (x+stageBranch hm hl 1 T)=0) : ∀ y, b y=0 := by
  have h0 : b x=0 := by simpa using he 0
  intro y
  obtain ⟨T,hT|hT⟩ := stage_affine_span s hm hl x hx y
  · rw [hT]
    simpa [map_add,h0] using he T
  exact hT.symm ▸ he T

theorem same_class_induction (s : Sample K ε m)
    (x : SelStage m 1) (hx : atSelmer m 1 x≠0)
    (step : ∀ k : ℕ, ∀ z : SelStage m (1+k), lowerSel m 1 k z=x →
      z ∈ (lowerSel m (1+k) 1).range) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 := by
  apply (rank_lift_iff s x hx).mpr
  intro k
  induction k with
  | zero => exact ⟨x,lowerSel_same x⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨u,hu⟩ := step k z hz
    exact ⟨u,by rw [lowerSel_next k u,hu,hz]⟩

theorem negative_lift_test (s : Sample K ε m) (hm : m≠0) (hl : m≠1)
    (hc : c<0) (he : Every m 1 c) :
    Module.finrank ℤ_[2] (Characters (SelInf m))=1 ↔
      ∀ k : ℕ, firstEquiv hm hl (loc hm hl (negativePair hc he)) ∈ (lowerSel m 1 k).range := by
  obtain ⟨-,hu,-,hms,hls,-⟩ := s.gates
  exact rank_lift_iff s _ (negative_nonbranch hm hl hu hms hls hc he)

end DotsCurve
#print axioms DotsCurve.lowerSel_next
#print axioms DotsCurve.stage_affine_test
#print axioms DotsCurve.same_class_induction
#print axioms DotsCurve.negative_lift_test
