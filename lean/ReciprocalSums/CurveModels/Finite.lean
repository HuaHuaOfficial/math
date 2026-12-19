import ReciprocalSums.CurveModels.Landing

/-! Finite set of *actual* upper half-plane representatives for every
possible pole of a given integral chart with nonzero denominator germ.
The proof takes the true orbit norm over level cosets. There is no
assumption that j or a pair of j-values separates a chosen CM packet. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ReciprocalSums.ModularForms
open UpperHalfPlane Polynomial Filter CongruenceSubgroup
open scoped MatrixGroups Manifold Topology Classical

variable {N : ℕ} {f : ℍ → ℂ}

theorem orbit_mask (hN : 1 < N)
    (hf : ∀ γ : SL(2,ℤ), γ ∈ Gamma0 N → ∀ z, f (γ • z) = f z)
    (hr : ∀ γ : SL(2,ℤ), Regular (fun z => f (γ • z))) (hd : MDiff f)
    (hne : ∃ z, f z ≠ 0) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z, f z = 0 → p.eval (jv z) = 0 := by
  let : NeZero N := ⟨by omega⟩
  let I := SL(2,ℤ) ⧸ Gamma0 N
  let : Fintype I := Fintype.ofFinite _
  let e : I := QuotientGroup.mk (1 : SL(2,ℤ))
  let r (i : I) : SL(2,ℤ) := if i=e then 1 else i.out⁻¹
  have he : r e = 1 := ite_eq_left rfl
  have hR (i : I) : (QuotientGroup.mk ((r i)⁻¹) : I)=i := by
    by_cases h : i=e
    · rw [h,he,inv_one]
    simp only [r,ite_eq_right h,inv_inv]
    exact Quotient.out_eq i
  let F (i : I) (z : ℍ) := f (r i • z)
  let U := ∏ i, F i
  have heval (z : ℍ) : U z = ∏ i, F i z := by simp only [U,Finset.prod_apply]
  have hfix : Fixed U := by
    intro γ z
    let π : Equiv.Perm I := MulAction.toPerm γ⁻¹
    have hg (i : I) : r i * γ * (r (π i))⁻¹ ∈ Gamma0 N := by
      have hm : (QuotientGroup.mk ((r i*γ)⁻¹) : I) =
          (QuotientGroup.mk ((r (π i))⁻¹) : I) := by
        rw [hR,mul_inv_rev]
        change γ⁻¹ • (QuotientGroup.mk ((r i)⁻¹) : I) = _
        rw [hR]
        rfl
      simpa only [inv_inv] using (QuotientGroup.eq.mp hm)
    have hi (i : I) (z : ℍ) : r i • (γ • z) =
        (r i*γ*(r (π i))⁻¹) • (r (π i) • z) := by
      rw [←mul_smul,←mul_smul,inv_mul_cancel_right]
    rw [heval,heval]
    refine Eq.trans ?_ (Equiv.prod_comp π (fun i => F i z))
    exact Finset.prod_congr rfl fun i _ =>
      (congrArg f (hi i z)).trans (hf _ (hg i) _)
  have hdf (i : I) : MDiff (F i) := by
    intro z
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt
      (A.act (r i) (a_of_diff hd (r i • z))))
  have hdu : MDiff U := MDifferentiable.prod (fun i _ => hdf i)
  have hsu : Slow U := by
    rw [show U = fun z => ∏ i, F i z from funext heval]
    exact (Regular.prod Finset.univ (F:=F) (fun i _ => hr (r i))).slow
  obtain ⟨p,hp⟩ := polynomial_of_slow hfix hdu hsu
  refine ⟨p,?_,fun z hz => ?_⟩
  · intro h
    have hu : U = 0 := by funext z;simp only [hp,h,eval_zero,Pi.zero_apply]
    obtain ⟨i,_,hi⟩ := (UpperHalfPlane.prod_eq_zero_iff
      (s:=Finset.univ) (f:=F) (fun i _ => hdf i)).mp hu
    obtain ⟨z,hz⟩ := hne
    apply hz
    have eq := congrFun hi ((r i)⁻¹ • z)
    simpa only [F,smul_inv_smul,Pi.zero_apply] using eq
  · rw [← hp,heval]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simpa only [F,he,one_smul] using hz)

theorem finitely_many (hN : 1 < N)
    (hf : ∀ γ : SL(2,ℤ), γ ∈ Gamma0 N → ∀ z, f (γ • z) = f z)
    (hr : ∀ γ : SL(2,ℤ), Regular (fun z => f (γ • z))) (hd : MDiff f)
    (hne : ∃ z, f z ≠ 0) :
    ∃ B : Finset ℍ, ∀ z, f z = 0 → ∃ γ : SL(2,ℤ), γ • z ∈ B := by
  obtain ⟨p,hp,hm⟩ := orbit_mask hN hf hr hd hne
  let W (z : ℍ) := p.eval (jv z)
  have hw : MDiff W := fun z => mdifferentiableAt_iff.mpr
    (AnalyticAt.differentiableAt ((a_of_diff jv_holo z).poly p))
  have ht : ∀ᶠ z in atImInfty, W z ≠ 0 := jv_nonzero hp
  have hn : W ≠ 0 := by
    obtain ⟨z,hz⟩ := ht.exists
    exact fun h => hz (congrFun h z)
  let V (z : ℍ) := {w : ℍ | W w = 0 → w = z}
  have hv (z : ℍ) : V z ∈ 𝓝 z := by
    have h : ∀ᶠ w in 𝓝[≠] z, W w ≠ 0 := by
      by_contra e
      exact hn (UpperHalfPlane.eq_zero_of_frequently (τ:=z) hw e)
    filter_upwards [eventually_nhdsWithin_iff.mp h] with w he
    exact fun h0 => Classical.byContradiction (fun e => he e h0)
  obtain ⟨t,ht'⟩ := (atImInfty_mem {z | W z ≠ 0}).mp ht
  obtain ⟨B,_,hB⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain t).elim_nhds_subcover
    V (fun z _ => hv z)
  refine ⟨B,fun z hz => ?_⟩
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd z
  have hw0 : W (γ • z) = 0 := by dsimp only [W];rw [jv_fixed γ z]; exact hm z hz
  have hδ : (γ • z).im < t := lt_of_not_ge (fun h => ht' _ h hw0)
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hB ⟨hγ,hδ.le⟩)
  obtain ⟨hmem,hx'⟩ := Set.mem_iUnion.mp hx
  exact ⟨γ,(hx' hw0).symm ▸ hmem⟩

theorem iev_regular (p : Pair ℤ) (hN : 1 < N) (γ : SL(2,ℤ)) :
    Regular (fun z => iev (second hN) (γ • z) p) := by
  have hpair (i : Fin 2) : Regular (fun z => ![jv (γ • z),second hN (γ • z)] i) := by
    fin_cases i
    · change Regular (fun z => jv (γ • z))
      simp_rw [jv_fixed γ]
      exact regular_jv
    · exact regular_second hN γ
  induction p using MvPolynomial.induction_on with
  | C k =>
    simp only [iev,MvPolynomial.eval₂Hom_C]
    exact Regular.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [iev,map_mul,MvPolynomial.eval₂Hom_X']
    exact hp.mul (hpair i)

end ReciprocalSums.ModularForms
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open ReciprocalSums.ModularForms UpperHalfPlane Filter Velu
open scoped MatrixGroups Manifold Topology Classical

theorem chart_finite {N : ℕ} (M : Model) (hN : 1<N)
    (he : ∀ᶠ z : ℍ in atImInfty, chart M N z 2 ≠ 0) :
    ∃ B : Finset ℍ, ∀ z : ℍ, chart M N z 2 = 0 → ∃ γ : SL(2,ℤ), γ • z ∈ B := by
  let f (z : ℍ) := chart M N z 2
  have ev (z : ℍ) : f z = iev (second hN) z (M 2) := by dsimp only [f];rw [chart_val M hN];rfl
  refine finitely_many (f:=f) hN ?_ ?_ ?_ he.exists
  · intro γ hγ z
    rw [ev,ev,iev,iev,jv_fixed γ z,fixed_second hN γ hγ]
  · intro γ
    simp_rw [ev]
    exact iev_regular (M 2) hN γ
  · intro z
    have ha : A f z := by
      apply (chart_holo M hN 2 _ z.im_pos).congr
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp only [Function.comp_apply,f,ofComplex_apply_of_im_pos hw]
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ha)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
set_option format.width 180
