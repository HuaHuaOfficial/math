import DotsComparison
import AstraCorank

/-! The canonical ℤ₂ action on any 2-primary abelian group, its
compatibility with every additive map and continuity for the discrete
topology. No choice of a divisible summand or basis enters this action. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Filter
open scoped Topology
variable {S T : Type} [AddCommGroup S] [AddCommGroup T] {x y : S} {n k : ℕ}

def localScalar (hp : TwoPrimary S) (a : ℤ_[2]) (x : S) : S :=
  a.appr (hp x).choose • x

theorem approx_compat (a : ℤ_[2]) (hx : (2:ℕ)^n • x=0) (hn : n≤k) :
    a.appr n • x=a.appr k • x :=
  nsmul_eq_nsmul_iff_modEq.mpr ((Nat.ModEq.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hx))
    ((Nat.modEq_iff_dvd' (a.appr_mono hn)).mpr (a.dvd_appr_sub_appr n k hn)))

theorem local_at (hp : TwoPrimary S) (a : ℤ_[2]) (hx : (2:ℕ)^n • x=0) :
    localScalar hp a x=a.appr n • x :=
  (approx_compat a (hp x).choose_spec (le_max_left _ n)).trans
    (approx_compat a hx (le_max_right _ _)).symm

theorem local_at_cast (hp : TwoPrimary S) (a : ℤ_[2]) (hx : (2:ℕ)^n • x=0)
    {i : ℕ} (hi : PadicInt.toZModPow n a=(i : ZMod (2^n))) :
    localScalar hp a x=i • x := by
  rw [local_at hp a hx,nsmul_eq_nsmul_iff_modEq]
  exact Nat.ModEq.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hx)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hi)

@[instance_reducible] def primaryModule (hp : TwoPrimary S) : Module ℤ_[2] S where
  smul := localScalar hp
  one_smul x := by
    obtain ⟨n,hn⟩ := hp x
    exact (local_at_cast hp 1 hn (i:=1) (by rw [map_one,Nat.cast_one])).trans (one_smul _ _)
  zero_smul x := by
    obtain ⟨n,hn⟩ := hp x
    exact (local_at_cast hp 0 hn (i:=0) (by rw [map_zero,Nat.cast_zero])).trans (zero_smul _ _)
  smul_zero a := by
    change localScalar hp a 0=0
    rw [localScalar,smul_zero]
  smul_add a x y := by
    obtain ⟨n,hn⟩ := hp x
    obtain ⟨k,hk⟩ := hp y
    have hx : (2:ℕ)^(n+k) • x=0 := by rw [add_comm,pow_add,mul_smul,hn,smul_zero]
    have hy : (2:ℕ)^(n+k) • y=0 := by rw [pow_add,mul_smul,hk,smul_zero]
    have hxy : (2:ℕ)^(n+k) • (x+y)=0 := by rw [smul_add,hx,hy,zero_add]
    change localScalar hp a (x+y)=localScalar hp a x+localScalar hp a y
    rw [local_at hp a hxy,local_at hp a hx,local_at hp a hy,smul_add]
  add_smul a b x := by
    obtain ⟨n,hn⟩ := hp x
    change localScalar hp (a+b) x=localScalar hp a x+localScalar hp b x
    rw [local_at hp a hn,local_at hp b hn,←add_smul]
    exact local_at_cast hp _ hn (by rw [Nat.cast_add,map_add];rfl)
  mul_smul a b x := by
    obtain ⟨n,hn⟩ := hp x
    change localScalar hp (a*b) x=localScalar hp a (localScalar hp b x)
    have ht : (2:ℕ)^n • (b.appr n • x)=0 := by rw [smul_comm,hn,smul_zero]
    rw [local_at hp b hn,local_at hp a ht,←mul_smul]
    exact local_at_cast hp _ hn (by rw [Nat.cast_mul,map_mul];rfl)

theorem smul_at [Module ℤ_[2] S] (a : ℤ_[2]) (hx : (2:ℕ)^n • x=0) :
    a • x=a.appr n • x := by
  have hz : (2:ℤ_[2])^n • x=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_smul_eq_nsmul] using
      (show (((2:ℕ)^n : ℕ) : ℤ_[2]) • x=0 from by rw [Nat.cast_smul_eq_nsmul,hx])
  obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp (a.appr_spec n)
  rw [Nat.cast_ofNat] at hz'
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2],←sub_eq_zero,←sub_smul,hz',mul_comm,mul_smul,hz,smul_zero]

theorem linear_on_primary [Module ℤ_[2] S] [Module ℤ_[2] T] (hp : TwoPrimary S)
    (f : S →+ T) (a : ℤ_[2]) (x : S) : f (a • x)=a • f x := by
  obtain ⟨n,hn⟩ := hp x
  have h : (2:ℕ)^n • f x=0 := by rw [←map_nsmul,hn,map_zero]
  rw [smul_at a hn,smul_at a h,map_nsmul]

theorem continuous_primary [TopologicalSpace S] [DiscreteTopology S] [Module ℤ_[2] S]
    (hp : TwoPrimary S) : ContinuousSMul ℤ_[2] S := by
  constructor
  rw [continuous_iff_continuousAt]
  rintro ⟨a,x⟩
  obtain ⟨n,hn⟩ := hp x
  have ho : IsOpen (Metric.closedBall (0:ℤ_[2]) ((2:ℝ)^(-(n:ℤ)))) :=
    IsUltrametricDist.isOpen_closedBall _ (by positivity)
  have h₁ : ∀ᶠ p : ℤ_[2] × S in 𝓝 (a,x), p.1-a ∈ Metric.closedBall (0:ℤ_[2])
      ((2:ℝ)^(-(n:ℤ))) :=
    (ho.preimage (continuous_fst.sub continuous_const)).mem_nhds
      (by simp [Metric.mem_closedBall])
  have h₂ : ∀ᶠ p : ℤ_[2] × S in 𝓝 (a,x), p.2=x :=
    ((isOpen_discrete {x}).preimage continuous_snd).mem_nhds rfl
  refine (continuousAt_const (y:=a • x)).congr ?_
  filter_upwards [h₁,h₂] with p h ha
  rw [Metric.mem_closedBall,dist_zero_right] at h
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
    (((p.1-a).norm_le_pow_iff_mem_span_pow n).mp (by simpa using h))
  have hz : (2:ℤ_[2])^n • x=0 := by
    rw [←show (((2:ℕ)^n:ℕ) : ℤ_[2])=(2:ℤ_[2])^n by push_cast;rfl,Nat.cast_smul_eq_nsmul,hn]
  change a • x=p.1 • p.2
  rw [ha,eq_comm,←sub_eq_zero,←sub_smul,hu,Nat.cast_ofNat,mul_comm,mul_smul,hz,smul_zero]

end DotsCurve
#print axioms DotsCurve.primaryModule
#print axioms DotsCurve.smul_at
#print axioms DotsCurve.linear_on_primary
#print axioms DotsCurve.continuous_primary
