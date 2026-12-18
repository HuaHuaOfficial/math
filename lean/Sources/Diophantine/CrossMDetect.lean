import DotsCrossGBase
import DotsTateDetection
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000
namespace DotsLift.CrossPrime.Triad
open DotsCurve DotsCurve.Center DotsCurve.TateImage DotsCurve.Evaluation DotsCurve.Horizontal G5.AstraTate G5.AstraShear Filter IsLocalRing AstraSelmer
open scoped Classical Topology
section Sec0
variable {χ : Quad ℚ} {p : ℕ} {m₀ m₁ : ℚ}
theorem reflect_det (U : Axes (Geom m₀ m₁)) (τ : Γ ℚ) (g : cutGroup χ) :
    (overCut U χ g).det=(overCut U χ (DotsCurve.TateImage.reflect χ τ g)).det := by
  let f := Matrix.detMonoidHom.comp (action U)
  change f g.val = f (DotsCurve.TateImage.reflect χ τ g).val
  rw [DotsCurve.TateImage.reflect_val,map_mul,map_mul,mul_comm (f τ),mul_assoc,←map_mul,
    mul_inv_cancel,map_one,mul_one]

theorem reflect_one (U : Axes (Geom m₀ m₁)) (τ : Γ ℚ) (g : cutGroup χ)
    (he : overCut U χ g=1) : overCut U χ (DotsCurve.TateImage.reflect χ τ g)=1 := by
  change action U g.val=1 at he
  change action U (DotsCurve.TateImage.reflect χ τ g).val=1
  rw [DotsCurve.TateImage.reflect_val,map_mul,map_mul,he,mul_one,←map_mul,mul_inv_cancel,map_one]

end Sec0
section Sec1
variable {I G B k : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommMonoid B] [TopologicalSpace B] [T1Space B] [Field k] [CharZero k]

variable {K : ℕ} {ε m₀ m₁ : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}
theorem Base.setting {U : Axes (Geom m₀ m₁)} (d : Base m₀ m₁ U χ τ)
    (u : Ultrafilter I) (ι : ℤ_[2] →+* k) {θ : cutGroup χ →* B}
    (φ : (I → B) →* k) (hc : Continuous θ)
    (ha : ∀ g, θ g*θ (DotsCurve.TateImage.reflect χ τ g)=1) (hp : ∃ x, DotsCurve.TateImage.weight θ φ x ^ 4 ≠ 1) :
    DotsCurve.Evaluation.Setting (DotsCurve.TateImage.twist (DotsCurve.TateImage.weight θ φ) ι (DotsCurve.TateImage.limit u (overCut U χ)))
      (DotsCurve.TateImage.joint I (overCut U χ) θ) (DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ)) :=
  TateImage.setting u ι φ d.layer d.full hc (reflect_det U τ)
    (reflect_one U τ) (DotsCurve.TateImage.reflect_twice d.order χ) ha hp

end Sec1
section Sec2
variable {m₀ m₁ : ℚ} {χ : Quad ℚ} {τ : Γ ℚ} {U : Axes (Geom m₀ m₁)}
variable {I B C k : Type*} [CommMonoid B] [CommMonoid C]
    [TopologicalSpace B] [T1Space B] [Field k] [CharZero k]

def strong (I : Type*) (U : Axes (Geom m₀ m₁)) (θ : cutGroup χ →* B)
    (c : Γ ℚ →* C) : Subgroup (I → cutGroup χ) :=
  DotsCurve.TateImage.joint I (overCut U χ) (θ.prod (c.comp (cutGroup χ).subtype))

omit [TopologicalSpace B] [T1Space B] in
theorem strong_iff {θ : cutGroup χ →* B} {c : Γ ℚ →* C} {g : I → cutGroup χ} :
    g ∈ strong I U θ c ↔ ∀ i, overCut U χ (g i)=1 ∧ θ (g i)=1 ∧ c (g i).val=1 := by
  rw [strong,joint_iff]
  exact forall_congr' fun i => and_congr_right fun _ =>
    ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem Base.strong_setting (d : Base m₀ m₁ U χ τ)
    (u : Ultrafilter I) (ι : ℤ_[2] →+* k) {θ : cutGroup χ →* B}
    (φ : (I → B) →* k) (hc : Continuous θ)
    (ha : ∀ g, θ g*θ (DotsCurve.TateImage.reflect χ τ g)=1) (hp : ∃ x, DotsCurve.TateImage.weight θ φ x ^ 4 ≠ 1)
    (c : Γ ℚ →* C) :
    DotsCurve.Evaluation.Setting (DotsCurve.TateImage.twist (DotsCurve.TateImage.weight θ φ) ι (DotsCurve.TateImage.limit u (overCut U χ)))
      (strong I U θ c) (DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ)) := by
  have w := d.setting u ι φ hc ha hp
  have incl : strong I U θ c ≤ DotsCurve.TateImage.joint I (overCut U χ) θ := by
    intro g hg
    exact joint_iff.mpr fun i => ⟨(strong_iff.mp hg i).1,(strong_iff.mp hg i).2.1⟩
  refine ⟨fun g hg => w.kernel g (incl hg),MonoidHom.normal_ker _,?_,?_,
    w.simple,w.involution,w.distinct⟩
  · intro g hg
    apply strong_iff.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := joint_iff.mp (w.stable g (incl hg)) i
    refine ⟨h₁,h₂,?_⟩
    rw [flip_app,DotsCurve.TateImage.reflect_val,map_mul,map_mul,(strong_iff.mp hg i).2.2,mul_one,
      ←map_mul,mul_inv_cancel,map_one]
  · obtain ⟨x,hx⟩ := hp
    have hψ (g : I → cutGroup χ) (hg : ∀ i, θ (g i)=1) : DotsCurve.TateImage.weight θ φ g=1 := by
      have he : each θ g=1 := funext hg
      rw [DotsCurve.TateImage.weight,MonoidHom.comp_apply,he,map_one]
    have he : DotsCurve.TateImage.weight θ φ x*DotsCurve.TateImage.weight θ φ (DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ) x)=1 := by
      rw [DotsCurve.TateImage.weight,MonoidHom.comp_apply,MonoidHom.comp_apply,←map_mul,
        show each θ x * each θ (DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ) x) = 1 from funext fun i => ha (x i),
        map_one]
    obtain ⟨r,hr,hr'⟩ := DotsCurve.TateImage.scalar d.layer d.full hc (reflect_det U τ) hψ he
    refine ⟨r,DotsCurve.TateImage.weight θ φ x^4,hx,by rw [DotsCurve.TateImage.twist_apply,hr',DotsCurve.TateImage.limit_one u hr,map_one],?_⟩
    exact fun g => ⟨DotsCurve.TateImage.word r g,DotsCurve.TateImage.comm_joint hr g,by rw [DotsCurve.TateImage.word,inv_mul_cancel_right]⟩

end Sec2
section Sec3
variable {m₀ m₁ : ℚ} {χ : Quad ℚ} {U : Axes (Geom m₀ m₁)} {τ : Γ ℚ}
    {I J B R : Type*} [Fintype J] [DecidableEq J]
    [CommMonoid B] [TopologicalSpace B] [T1Space B]
    [CommRing R] [IsLocalRing R] {n : ℕ}

def representation (u : Ultrafilter I) (π : ArithmeticFiber n →+* ResidueField R)
    (U : Axes (Geom m₀ m₁)) (θ : cutGroup χ →* B) (φ : (I → B) →* ResidueField R) :=
  DotsCurve.TateImage.twist (DotsCurve.TateImage.weight θ φ) (coeffTo π) (DotsCurve.TateImage.limit u (overCut U χ))

end Sec3
section Sec4
variable {I B k : Type*} [CommMonoid B] [Field k]
    {χ : Quad ℚ} {m₀ m₁ : ℚ} {U : Axes (Geom m₀ m₁)} {τ : Γ ℚ}
    {θ : cutGroup χ →* B} {p : ℕ} {n : I → ℕ} {u : Ultrafilter I}
    {z y : (I → cutGroup χ) → DotsCurve.Evaluation.V k} {ι : ℤ_[2] →+* k}

theorem strong_power {x : I → cutGroup χ} (h : x ∈ strong I U θ DotsCurve.TateImage.cyclo) (r : I → ℕ) :
    DotsCurve.Evaluation.powers x r ∈ strong I U θ DotsCurve.TateImage.cyclo := by
  apply strong_iff.mpr
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := strong_iff.mp h i
  simp only [DotsCurve.Evaluation.powers,map_pow,Subgroup.coe_pow,h₁,h₂,h₃,one_pow,and_self]

theorem aux_rank (d : RealBase m₀ m₁ U χ τ) (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ)
    (hn : Tendsto n (u:Filter I) atTop) (L : I → ℕ)
    {ρ : (I → cutGroup χ) →* M k}
    (S : DotsCurve.Evaluation.Setting ρ (strong I U θ DotsCurve.TateImage.cyclo) (DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ)))
    (hz : Cross ρ z) (hy : Cross ρ y) (hi : Independent ρ z y)
    (fz : MatrixLimit u ι z) (fy : MatrixLimit u ι y) :
    ∃ (ℓ : I → ℕ) (g : I → Γ ℚ), (∀ i, Auxiliary U χ τ p (n i) (L i) (ℓ i) (g i)) ∧
      wedge (z (DotsCurve.TateImage.atSquare χ g)) (y (DotsCurve.TateImage.atSquare χ g)) ≠ 0 := by
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (DotsCurve.Center.cut_open χ)).isCompact
  obtain ⟨η,hη,hw⟩ := S.rank hz hy hi
  let x := DotsCurve.TateImage.flip I (DotsCurve.TateImage.reflect χ τ) η * η
  have hx : x ∈ strong I U θ DotsCurve.TateImage.cyclo :=
    (strong I U θ DotsCurve.TateImage.cyclo).mul_mem (S.stable η hη) hη
  have hk (r : I → ℕ) : ρ (DotsCurve.Evaluation.powers x r)=1 := S.kernel _ (strong_power hx r)
  obtain ⟨Qz,hQz,ez⟩ := fz.modulus hn
  obtain ⟨Qy,hQy,ey⟩ := fy.modulus hn
  choose ℓ g j haux htest using fun i =>
    d.auxiliary hp hχ (strong_iff.mp hη i).1 (strong_iff.mp hη i).2.2
      (n i) (L i) ((hQz i).and (hQy i))
  let r := fun i => 2*j i+1
  have hu : ι (oddUnit u j) ≠ 0 := ((odd_unit u j).map ι).ne_zero
  have hz' := ez (DotsCurve.Evaluation.powers x r) (DotsCurve.TateImage.atSquare χ g) (fun i => (htest i).1)
  have hy' := ey (DotsCurve.Evaluation.powers x r) (DotsCurve.TateImage.atSquare χ g) (fun i => (htest i).2)
  refine ⟨ℓ,g,haux,?_⟩
  rw [hz',hy',fz.odd_eval hz hk j,fy.odd_eval hy hk j]
  have he : ∀ (a : k) (v w : DotsCurve.Evaluation.V k), wedge (a • v) (a • w) = a^2 * wedge v w := by
    intro a v w
    simp only [wedge,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hu) hw

end Sec4
section Sec5
variable {χ : Quad ℚ} {m₀ m₁ : ℚ} {U : Axes (Geom m₀ m₁)} {τ g : Γ ℚ}
    {p a L ℓ : ℕ}

open IsLocalRing
variable {I B R : Type*} [CommMonoid B] [TopologicalSpace B] [T1Space B]
    [CommRing R] [IsLocalRing R] {n : ℕ}

theorem RealBase.detect_at_prime (d : RealBase m₀ m₁ U χ τ) (hp : 0<p)
    (hχ : Cuts (-(p:ℚ)) χ) (u : Ultrafilter I)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField R)
    {θ : cutGroup χ →* B} (φ : (I → B) →* ResidueField R)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (DotsCurve.TateImage.reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, DotsCurve.TateImage.weight θ φ x = ζAt π ^ (2^r))
    {z y : (I → cutGroup χ) → DotsCurve.Evaluation.V (ResidueField R)}
    (hz : Cross (representation u π U θ φ) z) (hy : Cross (representation u π U θ φ) y)
    (hi : Independent (representation u π U θ φ) z y)
    (fz : MatrixLimit u (coeffTo π) z) (fy : MatrixLimit u (coeffTo π) y) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m₀ m₁, (2^(ν i):ℕ) • x=0 → G5.CTSk.act (stable m₀ m₁) (γ i ^ 2) x=x) ∧
      wedge (z (DotsCurve.TateImage.atSquare χ γ)) (y (DotsCurve.TateImage.atSquare χ γ)) ≠ 0 := by
  let _ := charzero_fiber π
  obtain ⟨x,hx⟩ := hζ
  have hs := d.toBase.strong_setting u (coeffTo π) φ hc ha
    ⟨x,by rw [hx]; exact zeta_high π hr⟩ DotsCurve.TateImage.cyclo
  obtain ⟨q,γ,he,hw⟩ := aux_rank d hp hχ hν b hs hz hy hi fz fy
  exact ⟨q,γ,he,fun i => (he i).fixed,hw⟩

end Sec5
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Base.setting
#print axioms DotsLift.CrossPrime.Triad.Base.strong_setting
#print axioms DotsLift.CrossPrime.Triad.aux_rank
#print axioms DotsLift.CrossPrime.Triad.RealBase.detect_at_prime
