import DotsEvaluationUniform

/-! CP205. Odd-power transport across specialization. The input is
an evaluation obtained by lifting *cochain matrices*, not a sequence
of cocycles: the crossed equation need hold only on the final fiber.
The varying odd exponents share a single nonzero scalar on that fiber. -/
noncomputable section
namespace DotsCurve.Evaluation
open Filter Topology
open scoped Classical
variable {I G D k : Type*} [Group G]
    [AddCommGroup D] [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [NonarchimedeanAddGroup D] [Module ℤ_[2] D] [ContinuousSMul ℤ_[2] D]
    [Field k]

omit [Module ℤ_[2] D] [ContinuousSMul ℤ_[2] D] in
theorem atU_sub (u : Ultrafilter I) (f g : I → D) :
    atU u (fun i => f i - g i) = atU u f - atU u g :=
  tendsto_nhds_unique (toU u _) ((toU u f).sub (toU u g))

omit [NonarchimedeanAddGroup D] in
theorem atU_nsmul (u : Ultrafilter I) (n : I → ℕ) (f : I → D) :
    atU u (fun i => n i • f i) = atU u (fun i => (n i : ℤ_[2])) • atU u f := by
  apply tendsto_nhds_unique (toU u _)
  simpa only [Nat.cast_smul_eq_nsmul] using (toU u (fun i => (n i:ℤ_[2]))).smul (toU u f)

def oddUnit (u : Ultrafilter I) (j : I → ℕ) : ℤ_[2] :=
  atU u (fun i => ((2*j i+1:ℕ):ℤ_[2]))

theorem odd_unit (u : Ultrafilter I) (j : I → ℕ) : IsUnit (oddUnit u j) := by
  have he : oddUnit u j = 2 * atU u (fun i => (j i:ℤ_[2])) + 1 := by
    unfold oddUnit
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact tendsto_nhds_unique (toU u _)
      ((tendsto_const_nhds.mul (toU u (fun i => (j i:ℤ_[2])))).add tendsto_const_nhds)
  rw [he,←IsLocalRing.notMem_maximalIdeal,←PadicInt.ker_toZMod,RingHom.mem_ker,
    map_add,map_mul,map_ofNat,map_one,show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  exact one_ne_zero

def powers (x : I → G) (n : I → ℕ) : I → G := fun i => x i ^ n i

omit [TopologicalSpace D] [CompactSpace D] [T2Space D] [NonarchimedeanAddGroup D]
  [Module ℤ_[2] D] [ContinuousSMul ℤ_[2] D] in
theorem power_diff (f : G → D) (x : G) (m : ℕ) :
    (∑ r ∈ Finset.range m, (f (x^r*x) - f (x^r) - f x)) =
      f (x^m) - f 1 - m • f x := by
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range]
  rw [←Finset.sum_sub_distrib]
  simp only [←pow_succ]
  rw [Finset.sum_range_sub (fun r => f (x^r)),pow_zero]

theorem varying_power {u : Ultrafilter I} {z : (I → G) → V k}
    {ρ : (I → G) →* M k} (hz : Cross ρ z)
    (f : I → G → D) (L : D →+ V k) (hL : IsClosed (L.ker : Set D))
    {ι : ℤ_[2] →+* k} (hι : ∀ (a : ℤ_[2]) d, L (a • d)=ι a • L d)
    (hf : ∀ x, L (atU u (fun i => f i (x i)))=z x)
    {x : I → G} (hx : ∀ n, ρ (powers x n)=1) (n : I → ℕ) :
    z (powers x n) = ι (atU u (fun i => (n i : ℤ_[2]))) • z x := by
  let e (i : I) (r : ℕ) := f i (x i ^ r * x i) - f i (x i ^ r) - f i (x i)
  have hd (a : I → ℕ) : atU u (fun i => e i (a i)) ∈ L.ker := by
    rw [AddMonoidHom.mem_ker]
    change L (atU u (fun i => f i ((powers x a * x) i) - f i (powers x a i) - f i (x i)))=0
    rw [atU_sub,atU_sub,map_sub,map_sub,hf,hf,hf,hz (powers x a) x,hx,Matrix.one_mulVec]
    abel
  have he := varying_sum hL hd n
  have h0 : z 1=0 := by
    have h := hz 1 1
    rw [one_mul,map_one,Matrix.one_mulVec] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  rw [AddMonoidHom.mem_ker] at he
  unfold e at he
  simp_rw [power_diff] at he
  change L (atU u (fun i => f i (powers x n i) - f i ((1:I → G) i) - n i • f i (x i)))=0 at he
  rw [atU_sub,atU_sub,atU_nsmul,map_sub,map_sub,hι,hf,hf,hf,h0,sub_zero] at he
  exact sub_eq_zero.mp he

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.odd_unit
#print axioms DotsCurve.Evaluation.varying_power