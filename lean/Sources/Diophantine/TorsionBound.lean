import DotsLocalLimit

/-! CP224. Uniformly over *all* abelian upper fields over this
quadratic cut, any fixed geometric dyadic torsion point is killed
by four. This uses two genuine commutator shears, not Bogomolov
homotheties or an assumed exponent bound. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer Center G5.AstraTate G5.AstraShear
open scoped Classical

variable {M : Type*} [AddCommGroup M] {W : Axes M}

theorem rep_int {y : ℕ → M} {a b : ℤ} (h : Rep W y a b) (n : ℕ) :
    y n=combine W n a b := by
  have hi : Rep W (fun i => combine W i a b) a b :=
    fun i => ⟨a,b,map_intCast _ _,map_intCast _ _,rfl⟩
  exact reps_at h hi (n:=n) rfl rfl

theorem integral_action {f : M →+ M} {a b c d : ℤ}
    (h : Describes W f !![(a:ℤ_[2]), (c:ℤ_[2]); (b:ℤ_[2]),(d:ℤ_[2])])
    (n : ℕ) (i j : ℤ) : f (combine W n i j) =
      combine W n (i*a+j*c) (i*b+j*d) := by
  have hP : f (W.P.point n)=combine W n a b :=
    rep_int (y:=fun n => f (W.P.point n)) h.1 n
  have hQ : f (W.Q.point n)=combine W n c d :=
    rep_int (y:=fun n => f (W.Q.point n)) h.2 n
  rw [combine_add,combine_mul,combine_mul]
  change f (i • W.P.point n + j • W.Q.point n) = _
  rw [map_add,map_zsmul,map_zsmul,hP,hQ]

theorem shear_fixed {f g : M →+ M} (hu : Describes W f upper)
    (hl : Describes W g lower) {P : M} {n : ℕ} (hn : (2^n:ℕ) • P=0)
    (hf : f P=P) (hg : g P=P) : (4:ℕ) • P=0 := by
  have hn' : (2^n:ℤ) • P=0 := by
    rw [show (2:ℤ)^n=↑((2:ℕ)^n) by simp,Nat.cast_smul_eq_nsmul ℤ,hn]
  obtain ⟨i,j,rfl⟩ := coordinates W n hn'
  have h₁ := integral_action (W:=W) (f:=f) (a:=1) (b:=0) (c:=4) (d:=1)
    (by norm_num [upper] at hu ⊢; exact hu) n i j
  have h₂ := integral_action (W:=W) (f:=g) (a:=1) (b:=4) (c:=0) (d:=1)
    (by norm_num [lower] at hl ⊢; exact hl) n i j
  have hj := ((coordinates_iff W n).mp (h₁.symm.trans hf)).1
  have hi := ((coordinates_iff W n).mp (h₂.symm.trans hg)).2
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_ofNat,←combine_mul]
  have hh : combine W n (4*i) (4*j)=combine W n 0 0 := by
    rw [coordinates_iff]
    constructor
    · convert hi using 1
      ring
    · convert hj using 1
      ring
  rw [hh,combine,zero_smul,zero_smul,zero_add]

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}

theorem Base.torsion_exponent (d : Base m U χ τ) {P : Geom m}
    {n : ℕ} (hn : (2^n:ℕ) • P=0)
    (hfix : ∀ a ∈ (commutator (cutGroup χ)).topologicalClosure,
      act m a.val P=P) : (4:ℕ) • P=0 := by
  obtain ⟨a,ha,hA⟩ := d.full _ upper_test.1 upper_test.2
  obtain ⟨b,hb,hB⟩ := d.full _ lower_test.1 lower_test.2
  have hP : Describes U (rho m a.val) (overCut U χ a) := matrix_spec U (rho m) a.val
  have hQ : Describes U (rho m b.val) (overCut U χ b) := matrix_spec U (rho m) b.val
  rw [hA] at hP
  rw [hB] at hQ
  exact shear_fixed hP hQ hn (hfix a ha) (hfix b hb)

theorem Base.abelian_exponent (d : Base m U χ τ) {P : Geom m} {n : ℕ}
    {B : Type*} [CommMonoid B] [TopologicalSpace B] [T1Space B]
    (θ : cutGroup χ →* B) (hc : Continuous θ)
    (hn : (2^n:ℕ) • P=0) (hfix : ∀ a ∈ θ.ker, act m a.val P=P) : (4:ℕ) • P=0 := by
  have hk : (commutator (cutGroup χ)).topologicalClosure ≤ θ.ker :=
    (commutator (cutGroup χ)).topologicalClosure_minimal (comm_trivial θ)
      (isClosed_singleton.preimage hc)
  exact d.torsion_exponent hn fun a ha => hfix a (hk ha)

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.Base.torsion_exponent
#print axioms DotsCurve.TateImage.Base.abelian_exponent