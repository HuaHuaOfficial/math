import ReciprocalSums.TateRepresentations.TateAuxRank
import ReciprocalSums.Diophantine.EvaluationSheet
import ReciprocalSums.Diophantine.ArithmeticStep

/-! The arithmetic height specialization: auxiliary primes
detect two independent specialized classes at a single place, and
the asserted congruences act on actual E[2^a] geometric points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.TateModule ReciprocalSums.Shear Evaluation Filter Horizontal
open scoped Classical Topology

theorem reps_at {D : Type*} [AddCommGroup D] {U : Axes D} {x y : ℕ → D}
    {a b c d : ℤ_[2]} {n : ℕ}
    (h : Rep U x a b) (g : Rep U y c d)
    (ha : ReciprocalSums.TateModule.digits n a=ReciprocalSums.TateModule.digits n c)
    (hb : ReciprocalSums.TateModule.digits n b=ReciprocalSums.TateModule.digits n d) :
    x n=y n := by
  obtain ⟨i,j,hi,hj,hx⟩ := h n
  obtain ⟨r,s,hr,hs,hy⟩ := g n
  have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub r i (2^n)).mp
    (hr.symm.trans (ha.symm.trans hi))
  have h₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub s j (2^n)).mp
    (hs.symm.trans (hb.symm.trans hj))
  rw [←hx,←hy,coordinates_iff]
  simpa using And.intro h₁ h₂

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ g : Γ ℚ}
    {p a L ℓ : ℕ}

theorem close_action (he : digitMat a (action U g)=digitMat a (action U τ))
    (x : Geom m) (hx : (2^a:ℕ) • x=0) : act m g x=act m τ x := by
  have hx' : (2^a:ℤ) • x=0 := by
    rw [show (2:ℤ)^a = ↑((2:ℕ)^a) by simp]
    rw [Nat.cast_smul_eq_nsmul ℤ,hx]
  obtain ⟨b,c,rfl⟩ := coordinates U a hx'
  have hf := matrix_spec U (rho m) g
  have ht := matrix_spec U (rho m) τ
  have hp := reps_at (n:=a) hf.1 ht.1 (congrArg (fun A => A 0 0) he)
    (congrArg (fun A => A 1 0) he)
  have hq := reps_at (n:=a) hf.2 ht.2 (congrArg (fun A => A 0 1) he)
    (congrArg (fun A => A 1 1) he)
  change rho m g (U.P.point a)=rho m τ (U.P.point a) at hp
  change rho m g (U.Q.point a)=rho m τ (U.Q.point a) at hq
  change rho m g _ = rho m τ _
  unfold combine
  rw [map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,hp,hq]

theorem Auxiliary.fixed (h : Auxiliary U χ τ p a L ℓ g)
    (x : Geom m) (hx : (2^a:ℕ) • x=0) : act m (g^2) x=x := by
  have he : digitMat a (action U (g^2))=digitMat a (action U 1) := by
    rw [h.square,map_one,map_one]
  exact (close_action he x hx).trans (act_one x)

open IsLocalRing
variable {I B R : Type*} [CommMonoid B] [TopologicalSpace B] [T1Space B]
    [CommRing R] [IsLocalRing R] {n : ℕ}

theorem RealBase.detect_at_prime (d : RealBase m U χ τ) (hp : 0<p)
    (hχ : Cuts (-(p:ℚ)) χ) (u : Ultrafilter I)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField R)
    {θ : cutGroup χ →* B} (φ : (I → B) →* ResidueField R)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    {z y : (I → cutGroup χ) → V (ResidueField R)}
    (hz : Cross (representation u π U θ φ) z) (hy : Cross (representation u π U θ φ) y)
    (hi : Independent (representation u π U θ φ) z y)
    (fz : MatrixLimit u (coeffTo π) z) (fy : MatrixLimit u (coeffTo π) y) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      wedge (z (atSquare χ γ)) (y (atSquare χ γ)) ≠ 0 := by
  let _ := charzero_fiber π
  obtain ⟨x,hx⟩ := hζ
  have hs := d.toBase.strong_setting u (coeffTo π) φ hc ha
    ⟨x,by rw [hx]; exact zeta_high π hr⟩ cyclo
  obtain ⟨q,γ,he,hw⟩ := aux_rank d hp hχ hν b hs hz hy hi fz fy
  exact ⟨q,γ,he,fun i => (he i).fixed,hw⟩

end ReciprocalSums.EllipticCurves.TateImage
