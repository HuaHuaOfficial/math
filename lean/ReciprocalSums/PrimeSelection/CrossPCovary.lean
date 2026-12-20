import ReciprocalSums.ModularForms.CrossHCalibrate
import ReciprocalSums.CMForms.CMPulseCovariance

/-! Joint autocorrelation for the genuinely three-root target and an
arbitrary finite abelian indexing group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Pulse
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM.Tate
open CM.AxisPair.Pulse (covary covary_map covary_rename covary_spectrum transform)
open Filter IntermediateField
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
variable {J B:Type} [Fintype J] [AddCommGroup B] {p:ℕ} {χ:Quad ℚ}
    {α β δ:ℚ} {ρ:AA→+*K₂} {Y:J→Geom α β} {i:J→B}

def Slide (i:J→B) (Y:J→Geom α β) (g:cutGroup χ) (s:B) : Prop :=
  ∃τ:Equiv.Perm J,∀j,i (τ j)=i j+s ∧ move α β g (Y j)=Y (τ j)


theorem covary_cut (h:∀g:cutGroup χ,∃s,Slide i Y g s) (k:ℕ) (δ:ℚ) (t:B) :
    covary i (Ray.fraction k δ ∘ Y) t ∈ cutField χ := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let γ:cutGroup χ := ⟨g,hg⟩
  obtain ⟨s,σ,hσ⟩ := h γ
  change g.toRingHom (covary i (Ray.fraction k δ ∘ Y) t)=_
  rw [covary_map]
  have he : g.toRingHom ∘ (Ray.fraction k δ ∘ Y) = (Ray.fraction k δ ∘ Y) ∘ σ := by
    funext j
    exact (Ray.fraction_move (Y j) k δ γ).trans (congrArg _ (hσ j).2)
  rw [he]
  exact covary_rename _ _ σ (u:=s) (fun j=>(hσ j).1)

theorem covary_rational (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {δ:ℚ} {G:Geom α β→K₂}
    (ht:∀j,Tendsto (fun k:ℕ=>ρ (Ray.fraction k δ (Y j))) atTop (𝓝 (G (Y j))))
    (t:B) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=covary i (G ∘ Y) t := by
  have hl : Tendsto (fun k:ℕ=>ρ (covary i (Ray.fraction k δ ∘ Y) t)) atTop
      (𝓝 (covary i (G ∘ Y) t)) := by
    simp only [covary,Function.comp_apply,map_sum,apply_ite,map_zero,map_mul]
    refine tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun l _=>?_))
    by_cases he : i j-i l=t
    · simp only [ite_eq_left he]
      exact (ht j).mul (ht l)
    simp only [ite_eq_right he]
    exact tendsto_const_nhds
  exact CM.AxisPair.Ray.dyadic_closed.mem_of_tendsto hl
    (Eventually.of_forall fun k=>CM.AxisPair.Ray.cut_dyadic hd hs (covary_cut h k δ t))

theorem integral_covary {i:J→B} {Y:J→Geom α β} {G:Geom α β→+K₂}
    (hc:Ray.Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1) (t:B) :
    ∃q:ℤ_[2],algebraMap ℚ_[2] K₂ (q:ℚ_[2])=covary i (G ∘ Y) t := by
  obtain ⟨q,hq⟩ := covary_rational (ρ:=ρ) (δ:=δ) (G:=G) h hd hs (fun j=>(hc _ (hb j)).1) t
  have hl : ‖q‖≤1 := by
    have hn : ‖algebraMap ℚ_[2] K₂ q‖=‖q‖ := PadicComplex.norm_extends' 2 q
    rw [←hn,hq,covary]
    refine CM.AxisPair.Ray.unit_sum _ (fun j=>CM.AxisPair.Ray.unit_sum _ (fun k=>?_) _) _
    split_ifs
    · exact Tube.mul_unit (hc.bounded (hb j)) (hc.bounded (hb k))
    simp
  exact ⟨⟨q,hl⟩,hq⟩

theorem transform_pair {α β δ:ℚ} {p:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {i:J→B} {Y:J→Geom α β} {G:Geom α β→+K₂} [Fintype B]
    (hc:Ray.Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1) :
    ∃ v:B→ℤ_[2],∀θ:AddChar B K₂, transform i (G ∘ Y) θ * transform i (G ∘ Y) θ⁻¹ =
      ∑t, θ t*incl (v t):=by
  choose v hv using integral_covary hc h hd hs hb
  refine ⟨v,fun θ=>?_⟩
  rw [transform,transform,←covary_spectrum]
  exact Finset.sum_congr rfl (fun t _=>congrArg (θ t*·) (hv t).symm)

end ReciprocalSums.CrossPrime.Triad.Pulse
end
