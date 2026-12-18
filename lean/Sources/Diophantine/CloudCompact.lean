import DotsCloudTile

namespace DotsLift.Cloud
open DotsLift.Chord DotsLift.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}

theorem level.interval (h : level (a:ℝ) (b:ℝ) x) :
    x ∈ Icc (fun _ : I => (b:ℝ)⁻¹) (fun _ => (a:ℝ)) := by
  constructor
  · intro r
    have h₁ : (x r)⁻¹ ≤ (b:ℝ) := by
      rw [←h.2.2]
      exact Finset.single_le_sum (f:=fun u => (x u)⁻¹)
        (fun u _ => (inv_pos.mpr (h.1 u)).le) (Finset.mem_univ r)
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (h.1 r)) h₁
  intro r
  change x r ≤ (a:ℝ)
  rw [←h.2.1]
  exact Finset.single_le_sum (f:=x) (fun u _ => (h.1 u).le) (Finset.mem_univ r)

theorem compact_level (a : ℚ) (hb : 0 < b) :
    IsCompact {x : I → ℝ | level (a:ℝ) (b:ℝ) x} := by
  let s := Icc (fun _ : I => (b:ℝ)⁻¹) (fun _ : I => (a:ℝ))
  let f : (I → ℝ) → ℝ × ℝ := fun X => (∑ r, X r, ∑ r, (X r)⁻¹)
  have hx (X : I → ℝ) (hX : X ∈ s) (r : I) : 0 < X r :=
    lt_of_lt_of_le (inv_pos.mpr (show 0 < (b:ℝ) by exact_mod_cast hb)) (hX.1 r)
  have hc : ContinuousOn f s := by
    intro X hX
    refine ContinuousAt.continuousWithinAt ?_
    unfold f
    refine ContinuousAt.prodMk ?_ ?_
    · exact (continuous_finsetSum (f:=fun i (y:I→ℝ) => y i) Finset.univ
        (fun i _ => continuous_apply i)).continuousAt
    exact tendsto_finsetSum (f:=fun i (y:I→ℝ) => (y i)⁻¹) (a:=fun i => (X i)⁻¹)
      Finset.univ (fun i _ => (continuous_apply i).continuousAt.inv₀ (hx X hX i).ne')
  have he : {X : I → ℝ | level (a:ℝ) (b:ℝ) X} = s ∩ f ⁻¹' {((a:ℝ),(b:ℝ))} := by
    ext X
    change level _ _ X ↔ X ∈ s ∧ f X = _
    constructor
    · intro h
      exact ⟨h.interval,Prod.ext h.2.1 h.2.2⟩
    rintro ⟨hs,he⟩
    exact ⟨hx _ hs,congrArg Prod.fst he,congrArg Prod.snd he⟩
  rw [he]
  exact isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

theorem cloud_level (hb : 0 < b) (h : x ∈ cloud a b i j) :
    level (a:ℝ) (b:ℝ) x := by
  refine closure_minimal (s:=base a b i j) ?_ (compact_level (I:=I) a hb).isClosed h
  rintro _ ⟨u,rfl,hu,_⟩
  exact hu.cast

theorem compact_cloud (i j : I) (a : ℚ) (hb : 0 < b) : IsCompact (cloud a b i j) :=
  (compact_level (I:=I) a hb).of_isClosed_subset isClosed_closure (fun _ h => cloud_level hb h)

theorem level.different {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} (h : level a b x)
    (hg : (n:ℝ)^2 < a*b) (i : Fin n) : ∃ k, x k ≠ x i := by
  by_contra! he
  have ha : (n:ℝ)*x i = a := by
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h.2.1
  have hb : (n:ℝ)*(x i)⁻¹ = b := by
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h.2.2
  have H : a*b = (n:ℝ)^2 := by
    rw [←ha,←hb,mul_mul_mul_comm,mul_inv_cancel₀ (h.1 i).ne',mul_one,sq]
  exact hg.ne H.symm

#print axioms level.interval
#print axioms compact_level
#print axioms compact_cloud
#print axioms level.different
end
end DotsLift.Cloud