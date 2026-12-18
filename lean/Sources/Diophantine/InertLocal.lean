import DotsDerivativeRelation

/-! CP240. Detection on actual geometric cocycles. Arbitrary
torsion-valued coboundaries vanish at both chosen arguments. The
inhomogeneous norm and congruence in the CM construction are kept
explicit; there is no assumption that a cocycle is nonzero. -/
noncomputable section
namespace DotsCurve.Derivative
open G5.AstraFrob G5.AstraTate AstraSelmer Center WeierstrassCurve TateImage Inert Good
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {m : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom m} {L : Subgroup (cutGroup χ)}
    {f : Geom m →+ fiber m ℓ k} {c b : L → Geom m}
    {σ g : L}


variable {K p b₀ : ℕ} {ε : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}

theorem eval_boundary (aux : Counted U χ τ p a b₀ ℓ γ) (red : Reduction m ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (hc : ∃ A : Geom m, (2^a:ℕ) • A=0 ∧ ∀ h : L, c h=move m h.val A-A) :
    c g=0 ∧ c σ=0 := by
  obtain ⟨A,hA,r⟩ := hc
  refine ⟨?_,?_⟩
  · rw [r,sub_eq_zero]
    change act m g.val.val A=A
    rw [hg,aux.fixed A hA]
  · rw [r]
    apply red.special.inj_tors a
    · rw [smul_sub,←map_nsmul,hA,map_zero,sub_zero]
    · rw [map_sub,sub_eq_zero]
      exact red.inertia _ hσ A

theorem inert_step [IsAlgClosed k] {B : Type*} [CommMonoid B] [TopologicalSpace B] [T1Space B]
    (s : Sample K ε m) (d : RealBase m U χ τ) (aux : Counted U χ τ p a b₀ ℓ γ)
    (ha : 2≤a) (red : Reduction m ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (θ : cutGroup χ →* B) (ht : Continuous θ)
    (hi : ∀ h, θ h*θ (reflect χ τ h)=1)
    (hX : ∀ h∈θ.ker, move m h X=X) (hY : ∀ h∈θ.ker, move m h Y=Y)
    (hc : Descent X Q a L c)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b)
    (hperiod : move m (σ.val^(ℓ+1)) Y=Y)
    (htrace : orbitTrace σ.val (ℓ+1) Y=pointTrace m ℓ • X)
    (hred : f Y=frob k (muBar m ℓ) (f X)) :
    b g=0 ∧ (c g=0 → (2:ℕ) • b σ=0) ∧ (b σ=0 → (8:ℕ) • c g=0) := by
  have hx := abelian_of_character θ ht hX
  have hy := abelian_of_character θ ht hY
  have hg' : g.val∈θ.ker := by
    rw [show g.val=squareAt χ γ from Subtype.ext hg,MonoidHom.mem_ker]
    exact d.scalar_square hi γ aux.sign
  have hd : (2^a:ℕ) ∣ ℓ+1 :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ a)) aux.minus
  obtain ⟨r,hr⟩ := (show (2:ℤ)^a ∣ (ℓ:ℤ)+1 by exact_mod_cast hd)
  obtain ⟨t,hs⟩ := aux.traceDvd
  have h := red.analysis s aux d.real ha hr hs
  have hr' := Derivative.compare red hg hσ hc hb hx hy (hX _ hg') hperiod htrace hred hr hs
  refine ⟨transverse red hg hσ aux.minus h.identity (hY _ hg')
    (by rw [hy.comm_diff,hY _ hg']) hb,?_,?_⟩
  · intro he
    apply red.special.inj_tors a
    · rw [smul_comm,hb.torsion,smul_zero]
    · rw [map_nsmul]
      exact (h.detect hr').1 (by rw [he,map_zero])
  · intro he
    apply red.special.inj_tors a
    · rw [smul_comm,hc.torsion,smul_zero]
    · rw [map_nsmul]
      exact (h.detect hr').2 (by rw [he,map_zero])

end DotsCurve.Derivative
#print axioms DotsCurve.Derivative.eval_boundary
#print axioms DotsCurve.Derivative.inert_step