import ReciprocalSums.Descent.SplitPrimes.Pack
import ReciprocalSums.Descent.TubeLift

/-! The finite autocorrelations of rational truncations are
already in the specified quadratic cut. Its dyadic place splits. Thus
their actual limits descend to Q₂ without a local reciprocity axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative IntermediateField
open scoped Classical Topology

local notation "K₂" => ℂ_[2]
variable {J:Type} [Fintype J] {n p:ℕ} {χ:Quad ℚ} {m:ℚ} {ρ:AA→+*K₂}
    {Y:J→Geom m} {i:J→ZMod (2^n)}

def cross {R:Type} [CommRing R] (i:J→ZMod (2^n)) (Y:J→R) (t:ZMod (2^n)) : R :=
  ∑ j, ∑ k, if i j-i k=t then Y j * Y k else 0

theorem cross_map {R S:Type} [CommRing R] [CommRing S]
    (i:J→ZMod (2^n)) (Y:J→R) (t:ZMod (2^n)) (f:R→+*S) :
    f (cross i Y t)=cross i (f ∘ Y) t := by
  simp only [cross,map_sum,apply_ite,map_mul,map_zero,Function.comp_apply]

theorem cross_rename {R:Type} [CommRing R] {u:ZMod (2^n)} (Y:J→R) (t:ZMod (2^n))
    (σ:Equiv.Perm J) (hσ:∀j,i (σ j)=i j+u) :
    cross i (Y ∘ σ) t=cross i Y t := by
  unfold cross
  conv_rhs =>
    rw [← Equiv.sum_comp σ]
    arg 2
    ext j
    rw [← Equiv.sum_comp σ]
  simp only [hσ,add_sub_add_right_eq_sub,Function.comp_apply]

def fraction (k:ℕ) (δ:ℚ) (P:Geom m) : AA :=
  let f : Geom m → AA := fun Q => match Q with
    | .zero => 0
    | .some x y _ => -(x-1)/(y-(x-1))
  f ((2^k:ℕ) • (P+P)) / (2:AA)^k / (2*(δ:AA))

theorem fraction_move (P:Geom m) (k:ℕ) (δ:ℚ) (g:cutGroup χ) :
    g.val (fraction k δ P)=fraction k δ (move m g P) := by
  unfold fraction
  rw [←map_add,←map_nsmul,map_div₀,map_div₀,map_pow,map_ofNat,map_mul,map_ofNat,map_ratCast]
  cases (2^k:ℕ) • (P+P) with
  | zero => exact congrArg (fun z:AA=>z/(2:AA)^k/(2*(δ:AA))) (map_zero g.val)
  | some x y h =>
    change g.val (-(x-1)/(y-(x-1))) / _ / _ =
      (-(g.val x-1)/(g.val y-(g.val x-1))) / (2:AA)^k / (2*(δ:AA))
    rw [map_div₀,map_neg,map_sub,map_sub,map_sub,map_one]

theorem cross_cut (h:∀g:cutGroup χ,∃s,Shift i Y g s) (k:ℕ) (δ:ℚ) (t:ZMod (2^n)) :
    cross i (fraction k δ ∘ Y) t ∈ cutField χ := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let γ:cutGroup χ := ⟨g,hg⟩
  obtain ⟨s,σ,hσ⟩ := h γ
  change g.toRingHom (cross i (fraction k δ ∘ Y) t)=_
  rw [cross_map]
  have he : g.toRingHom ∘ (fraction k δ ∘ Y) = (fraction k δ ∘ Y) ∘ σ := by
    funext j
    exact (fraction_move (Y j) k δ γ).trans (congrArg _ (hσ j).2)
  rw [he]
  exact cross_rename _ _ σ (u:=s) (fun j=>(hσ j).1)

theorem cut_dyadic (hd:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {x:AA} (h:x∈cutField χ) : ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=ρ x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ (-(p:ℚ))) (show 0<2 by decide)
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  let f : ℚ_[2]→ₐ[ℚ] K₂ := (algebraMap ℚ_[2] K₂).toRatAlgHom
  have ht : (f r)^2=(ρ z)^2 := by
    rw [← map_pow,← map_pow,←hr,hz]
    simp [ι]
  have hh : cutField χ ≤ IntermediateField.comap ρ.toRatAlgHom f.fieldRange := by
    rw [cut_adjoin χ hd hz]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    change ∃q:ℚ_[2], f q=ρ z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with he|he
    · exact ⟨r,he⟩
    exact ⟨-r,by rw [map_neg,he,neg_neg]⟩
  exact hh h

theorem dyadic_closed : IsClosed (Set.range (algebraMap ℚ_[2] K₂)) := by
  have he : Isometry (algebraMap ℚ_[2] K₂) := by
    refine isometry_iff_dist_eq.mpr (fun x y=>?_)
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact PadicComplex.norm_extends' 2 (x-y)
  exact he.isClosedEmbedding.isClosed_range

theorem cross_rational (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {δ:ℚ} {G:Geom m→K₂}
    (ht:∀j,Tendsto (fun k:ℕ=>ρ (fraction k δ (Y j))) atTop (𝓝 (G (Y j))))
    (t:ZMod (2^n)) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=cross i (G ∘ Y) t := by
  have hl : Tendsto (fun k:ℕ=>ρ (cross i (fraction k δ ∘ Y) t)) atTop
      (𝓝 (cross i (G ∘ Y) t)) := by
    simp only [cross,Function.comp_apply,map_sum,apply_ite,map_zero,map_mul]
    refine tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun l _=>?_))
    by_cases he : i j-i l=t
    · simp only [ite_eq_left he]
      exact (ht j).mul (ht l)
    simp only [ite_eq_right he]
    exact tendsto_const_nhds
  exact dyadic_closed.mem_of_tendsto hl
    (Eventually.of_forall fun k=>cut_dyadic hd hs (cross_cut h k δ t))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
