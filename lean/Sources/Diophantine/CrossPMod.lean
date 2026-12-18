import DotsCrossPFour

/-! The actual unscaled Tate lattice over every sufficiently large
imaginary prime cut; no assertion that a companion Selmer group vanishes. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk G5.AstraTate DotsCurve.TateImage
open DotsCurve.Center (cutGroup cut_open)
open AstraSelmer (Γ Quad Cuts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : ℚ} {U : Axes (Geom α β)} {δ : Γ ℚ}

theorem Four.diagonal (hd : Four U δ) : Layer 1 (action U δ) diag₀ := by
  have hp : U.P.point 2+U.P.point 2 = U.P.point 1 := U.P.step 1
  obtain ⟨dP,dQ⟩ := hd.1
  apply desc_two (a:=3) (b:=0) (c:=0) (d:=1) (matrix_spec U (rho α β) δ)
  · change act (stable α β) δ _ = _
    rw [dP,←hp,combine,zero_smul,add_zero]
    abel
  · change act (stable α β) δ _ = _
    simpa [combine] using dQ
  · refine ⟨!![1,0;0,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
      fin_cases i <;> fin_cases j <;> norm_num [red,diag₀,RingHom.mapMatrix_apply,smul_eq_mul]

theorem Four.zero_trace (hd : Four U δ) (ht : RealConj δ) :
    (action U δ).trace=0 :=
  trace_zero (by rw [←map_pow,ht.order,map_one]) hd.diagonal

theorem Four.mod_four (hd : Four U δ) (h : RadicalFrame α β) :
    ModFour (action U) := by
  have hp : U.P.point 2+U.P.point 2 = U.P.point 1 := U.P.step 1
  have hq : U.Q.point 2+U.Q.point 2 = U.Q.point 1 := U.Q.step 1
  obtain ⟨σ,sP,sQ⟩ := hd.2.1
  obtain ⟨τ,tP,tQ⟩ := hd.2.2.1
  refine ⟨?_,⟨δ,hd.diagonal⟩,⟨σ,?_⟩,⟨τ,?_⟩⟩
  · intro g
    have hf := rho_fixed (h.pos.trans h.lt).ne' h.pos.ne' h.lt.ne'
    exact desc_one (matrix_spec U (rho α β) g) (hf g _ U.span.p2) (hf g _ U.span.q2)
  · apply desc_two (a:=1) (b:=0) (c:=2) (d:=1) (matrix_spec U (rho α β) σ)
    · change act (stable α β) σ _ = _
      simpa [combine] using sP
    · change act (stable α β) σ _ = _
      rw [sQ,←hp,combine,two_zsmul,one_smul,add_comm]
    · refine ⟨!![0,1;0,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,up,RingHom.mapMatrix_apply,smul_eq_mul]
  · apply desc_two (a:=1) (b:=2) (c:=0) (d:=1) (matrix_spec U (rho α β) τ)
    · change act (stable α β) τ _ = _
      rw [tP,←hq,combine,two_zsmul,one_smul]
    · change act (stable α β) τ _ = _
      simpa [combine] using tQ
    · refine ⟨!![0,0;1,0],?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> norm_num [red,lo,RingHom.mapMatrix_apply,smul_eq_mul]


def overCut (V : Axes (Geom α β)) (χ : Quad ℚ) : cutGroup χ →* T :=
  (action V).comp (cutGroup χ).subtype

theorem overCut_pure (h : RadicalFrame α β) (hd : Four U δ) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ∀ χ : Quad ℚ, Cuts (-(p:ℚ)) χ →
      ModFour (overCut U χ) ∧ Full (overCut U χ) := by
  let f := (digitMat 2).toMonoidHom.comp (action U)
  obtain ⟨B,hB⟩ := escape f
  refine ⟨B,?_⟩
  intro p hp hpr χ hχ
  have hl (x : F) (hx : ∃ g, Layer 1 (action U g) x) : ∃ g, Layer 1 (overCut U χ g) x := by
    obtain ⟨g,hg⟩ := hx
    obtain ⟨t,he⟩ := covered (f:=f) (hB p hp hpr χ hχ) g
    exact ⟨t,hg.digits he⟩
  have hm := hd.mod_four h
  have hf : ModFour (overCut U χ) := ⟨fun g => hm.trivial g.val,hl _ hm.d,hl _ hm.u,hl _ hm.l⟩
  let _ : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  exact ⟨hf,hf.pure ((action_continuous U).comp continuous_subtype_val)⟩


theorem RadicalFrame.tower (h : RadicalFrame α β) (ht : RealConj δ) :
    ∃ (V : Axes (Geom α β)) (B : ℕ),
      Four V δ ∧ (action V δ).trace=0 ∧
      ∀ p > B, p.Prime → ∀ χ : Quad ℚ, Cuts (-(p:ℚ)) χ →
        ModFour (overCut V χ) ∧ Full (overCut V χ) := by
  obtain ⟨V,hV⟩ := h.four ht
  obtain ⟨B,hB⟩ := overCut_pure h hV
  exact ⟨V,B,hV,hV.zero_trace ht,hB⟩

#print axioms Four.mod_four
#print axioms Four.zero_trace
#print axioms overCut_pure
#print axioms RadicalFrame.tower
end DotsLift.CrossPrime.Triad
