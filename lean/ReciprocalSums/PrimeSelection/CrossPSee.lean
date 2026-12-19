import ReciprocalSums.PrimeSelection.CrossPStamps

/-! Reading the normalized offset and the unscaled parameter from
the very same CM point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Tate.DyadicMarker CM.Return CM.Return.Landing
open CM.AxisPair CM.AxisPair.Hilbert CM.AxisPair.Facing
open CM.Dyadic CM.Velu CM.QSeries CM.QSeries.Quay CM.QSeries.Jet
open Tube Tube.WireLog Filter UpperHalfPlane WeierstrassCurve
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.Selmer (Quad Cuts Γ ι)
open ReciprocalSums.Frobenius (ZI AA)
open scoped Classical Topology nonZeroDivisors
namespace Stream
local notation "K₂" => ℂ_[2]
variable {α β δ:ℚ} {N p n j:ℕ} {M:Model} {z:ℍ} {χ:Quad ℚ}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}

variable {P:Geom α β}

theorem unpack_scaled (pk:Packet α β)
    {X Y:K₂} {hX:(E (α:K₂) (β:K₂)).Nonsingular X Y}
    (he:actualPlace (σ.comp ιc) α β P=.some X Y hX) (hy:Y≠0) :
    ∃(x y:K₂) (h:(ReciprocalSums.EllipticCurves.E ((β:K₂)/(α:K₂))).Nonsingular x y),
      near pk (σ.comp ιc) P=.some x y h ∧ y≠0 ∧ x≠1 ∧ X=(α:K₂)*x := by
  have hq := (Ray.slopes (β:K₂) pk.disk.complex
      (Rat.cast_ne_zero.mpr pk.disk.nz)).apply_symm_apply (actualPlace (σ.comp ιc) α β P)
  change Ray.slopes (β:K₂) pk.disk.complex (Rat.cast_ne_zero.mpr pk.disk.nz)
    (near pk (σ.comp ιc) P) = _ at hq
  rw [he] at hq
  cases eq : near pk (σ.comp ιc) P with
  | zero =>
    rw [eq] at hq
    change (Affine.Point.zero:Points (α:K₂) (β:K₂))=.some X Y hX at hq
    contradiction
  | some x y h =>
    rw [eq] at hq
    erw [Affine.Point.some.injEq] at hq
    have hx : incl (Disk.root α)^2*x=X:=hq.1
    have hxy : incl (Disk.root α)^3*y=Y:=hq.2
    have hn : y≠0:=right_ne_zero_of_mul (hxy.trans_ne hy)
    have hu : x≠1 := by
      intro hx'
      have hm:=ReciprocalSums.EllipticCurves.equation.mp h.1
      apply pow_ne_zero 2 hn
      simpa [hx'] using hm
    rw [pk.disk.complex] at hx
    exact ⟨x,y,h,rfl,hn,hu,hx.symm⟩

theorem see (pk:Packet α β) (F:ComplexFrame α β) {c:ℂ} {hN:1<N}
    {U:PairClass} (h:F.Param M hN 0 c)
    (ha:AlgebraicAt ιc U) (hj:dualJ U=bothJ hN z) (hy:Landing.chart M N z 1≠0)
    (hs:Landing.chart M N z 2≠0) (ht:Action σ ιc g τ) (w:ℤ_[2]ˣ) (δ:ℚ) :
    let P:=move α β (g w) (Triad.read ιc M α β U)
    let Q:=near pk (σ.comp ιc) P
    (∃(x y:K₂) (hx:(ReciprocalSums.EllipticCurves.E ((β:K₂)/(α:K₂))).Nonsingular x y),Q=.some x y hx ∧ y≠0) ∧
      Landing.chart (adjusted M α) N z 0≠Landing.chart (adjusted M α) N z 2 ∧
      dist1 Q=τ w (offset (adjusted M α) N z) ∧
      Triad.tag (σ.comp ιc) (δ:K₂) P=τ w (Quay.scalar M N δ z) := by
  dsimp only
  have hα:=pk.disk.nz
  have hβ:=pk.positive.1.ne'
  have hab:=pk.positive.2.ne'
  have hx := (F.read_at hα hβ hab h ha hj hs).1
  have he : (τ w).comp ιc ∘ coords M (liftJ ιc U) = τ w ∘ Landing.chart M N z := by
    rw [chart_val M hN z,show ⇑((τ w).comp ιc)=τ w ∘ ιc from rfl,Function.comp_assoc,
      coords_map, show ιc ∘ liftJ ιc U=dualJ U from ha,hj]
  have hα' : (τ w).comp ιc (ι ℚ α)=(α:K₂) := map_ratCast _ α
  have hβ' : (τ w).comp ιc (ι ℚ β)=(β:K₂) := map_ratCast _ β
  obtain ⟨h₁,h₂⟩ := Triad.project_map ((τ w).comp ιc) hα' hβ' hx
  rw [he] at h₁ h₂
  have hz : (τ w ∘ Landing.chart M N z) 2 ≠ 0 := (map_ne_zero_iff _ (τ w).injective).mpr hs
  have hv : (τ w ∘ Landing.chart M N z) 1 ≠ 0 := (map_ne_zero_iff _ (τ w).injective).mpr hy
  let P₀:=move α β (g w) (Triad.read ιc M α β U)
  have hr : actualPlace (σ.comp ιc) α β P₀ =
      toPoint (u:=(α:K₂)) (v:=(β:K₂)) (τ w ∘ Landing.chart M N z) := by
    unfold P₀
    rw [acted ht]
    exact h₂.symm
  unfold toPoint at hr
  rw [Projective.Point.toAffine_of_Z_ne_zero h₁ hz] at hr
  obtain ⟨x,y,hx',hq,hny,hnx,hcoord⟩ := unpack_scaled pk hr (div_ne_zero hv hz)
  obtain ⟨hw,hw'⟩ := adjusted_read M N z (τ w) hα hs hcoord hnx
  refine ⟨⟨x,y,hx',hq,hny⟩,hw,?_,?_⟩
  · rw [show near pk (σ.comp ιc) (move α β (g w) (Triad.read ιc M α β U)) =
        _ from hq]
    exact hw'
  unfold Triad.tag
  rw [acted ht,Quay.scalar,map_div₀,map_div₀,map_neg,map_ratCast]
  exact F.tagged hα hβ hab h ha hj hs (τ w) (δ:K₂)

end Stream
end ReciprocalSums.CrossPrime.Triad
