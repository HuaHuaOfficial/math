import ReciprocalSums.SimultaneousPrimes.CrossGenuine
import ReciprocalSums.SimultaneousPrimes.CrossReady
import ReciprocalSums.SimultaneousPrimes.CrossMass
import ReciprocalSums.SimultaneousPrimes.CrossCap
import ReciprocalSums.SimultaneousPrimes.CrossHot

/-! The same congruence class, open rectangle and six directions are used
for every test and for the final ideal. The modulus is prepared before
the comparison parameters are fixed. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.PrimesInNumberFields (orient smallCut)
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000

private theorem common_scale (H L A R : ℕ) (hH : 0 < H) (Z₀ : ℝ) :
    ∃ Z B : ℕ, R ≤ Z ∧ 2*A ≤ Z^stretch ∧ R ≤ Z^stretch ∧
      Z₀ ≤ (Z:ℝ) ∧ H*B = Z^stretch ∧ L ≤ B ∧ 0 < B := by
  obtain ⟨n,hn⟩ := exists_nat_gt Z₀
  let Z := H*(n+R+2*A+H*(L+1))
  have hZ : n+R+2*A+H*(L+1) ≤ Z := Nat.le_mul_of_pos_left _ hH
  have hs : stretch ≠ 0 := by have := stretch_ge;omega
  have hh := Nat.le_self_pow hs Z
  have hd : H ∣ Z := dvd_mul_right _ _
  obtain ⟨B,hB⟩ := hd.trans (dvd_pow_self Z hs)
  have hl : L+1 ≤ B := Nat.le_of_mul_le_mul_left (by rw [← hB];omega) hH
  refine ⟨Z,B,by omega,by omega,by omega,?_,hB.symm,by omega,by omega⟩
  exact hn.le.trans (Nat.cast_le.mpr (by omega))

theorem choose_site {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}
    {D : Frame 6} {β : 𝓞 E} (N : NormPlane D.forms e)
    (hE : Module.finrank ℚ E = 2) (hβ : β^2=(disc D.forms:𝓞 E)) (ho : 0 < orient e β)
    (hc : Coordinates D.forms) (h : NormPlane.Ready D N) :
    SingleSample D := by
  have hn := h.toFixed.nonzero hE
  have hn' := h.toFixed.old_norm hE
  obtain ⟨H,hH,hb⟩ := N.bounded h.good
  obtain ⟨σ,τ,T,he,hw⟩ := window_estimate N h.good hE hβ ho hn hH
  obtain ⟨W,hW,hπ⟩ := budgeted hE he _ h.toFixed.step_pos
  obtain ⟨C,Z₀,-,-,hcap⟩ := N.actual_cap hE h.good h.idx
  let A := (univ.sup fun i => height (N.rows i))+1
  have ha : 1 ≤ A := Nat.succ_pos _
  have hr (i : Fin 6) : height (N.rows i) ≤ A :=
    (Finset.le_sup (f:=fun i => height (N.rows i)) (mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨q,hq,P,hm⟩ := mass_at_common_scale e hE A (N.bill D)
    (N.denominator D W) C (h.toFixed.den_pos hE hW)
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (((hm.and (h.toFixed.real_controls hc ha hr q P)).and (h.genuine hE hW hπ P)).and
      (N.scaled h.good H (Ideal.absNorm (N.oldIdeal D))))
  apply N.single_of_support hE h.good
  intro L
  obtain ⟨Z,B,hZ,hA,hX,hZ₀,hscale,hL,hB⟩ := common_scale H L A R hH Z₀
  have hlarge := (hR Z hZ).2 B hB hscale
  obtain ⟨⟨hm',ht⟩,hg⟩ := (hR (Z^stretch) hX).1
  have hb' := hb B hB
  have hw' := hw B hB
  rw [hscale] at hb' hw'
  have hs := ht B hb' (fun x y hy => (hlarge x y hy).2)
  obtain ⟨Ω,hΩ⟩ := hg B A q hw' hb'
    (fun x y hy i => lt_of_le_of_lt (by positivity) ((hlarge x y hy).1 i)) hs
  let X := Z^stretch
  let S := N.siteList D B X
  let g := N.axisGate D B A X
  let M := (smallCut P X).primesLE
  have hf := hcap Z hZ₀ (N.oldIdeal D) S g (broad (N.fees D) g X M) A q P
    hA hq hn hn' (by
      intro α hα
      obtain ⟨x,y,hxy,hc',hy⟩ := N.site_origin (B:=B) (X:=X) α hα
      exact ⟨x,y,hxy,hc',(hlarge x y hy).1⟩) hs
  obtain ⟨z,hz⟩ := hm' S (N.oldIdeal D) N.rows (N.fees D) g
    (NormPlane.fresh D (smallCut P X)) M (smallCut P X) (NormPlane.fraction E)
    (fun d => (d:ℝ)^2 * scaleLoss P X) Ω hn hn'.le hs hΩ hf
  exact ⟨B,normCut e X,z,X,N.oldIdeal D,S,g,hL,hn',
    fun α hα => N.site_origin (B:=B) (X:=X) α hα,hz⟩

theorem narrow_six : NarrowSelection 6 := selection @choose_site

end ReciprocalSums.CrossKai
