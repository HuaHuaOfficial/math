import ReciprocalSums.Quantitative.PositiveMass
import ReciprocalSums.Quantitative.Refinement
import ReciprocalSums.Quantitative.NormPrimes
import ReciprocalSums.Quantitative.IdealMainTerm
import ReciprocalSums.Quantitative.Conditions

/-! Quantitative preservation of the common-scale κ-row sieve.
The arithmetic support includes scalar inert ideals until a narrower window
is chosen.  Both refinements and sample extraction preserve cardinality. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.PrimesInNumberFields (orient smallCut)
open ReciprocalSums.Quantitative
noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 4000

variable {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}

/-- Lift each principal generator to a lattice point. Equal pairs would give
equal generators, so passing to the image retains the full lower bound. -/
private theorem lift_points {D : Frame κ} (N : NormPlane D.forms e)
    (hE : Module.finrank ℚ E = 2) (h : Admissible D)
    {B L X : ℕ} {g : Fin κ → ℤ → Prop} {c : Ideal (𝓞 E)}
    (hc : Ideal.absNorm c = N.charge * G D none)
    (hs : ∀ x y : ℤ, openSite D B x y →
      (∀ i, (G D (some i):ℤ) * (max N.index L:ℕ) < V D.forms x y (some i)) ∧
       (G D none:ℤ) * ((max N.index L:ℕ):ℤ)^2 < V D.forms x y none)
    (A : Finset (𝓞 E))
    (hA : ∀ α ∈ A, α ∈ N.latticeSites D B X ∧
      rowProduct e N.rows (primeWeight (N.rowFactors D) g X) α ≠ 0 ∧
      ∃ I : Ideal (𝓞 E), Prime I ∧ gen α = c * I) :
    ∃ s : Finset (ℤ × ℤ), (∀ z ∈ s, Raw D L B z) ∧ s.card = A.card := by
  have lift (α : ↥A) : ∃ z : ℤ × ℤ, α.val = N.point z.1 z.2 ∧ Raw D L B z := by
    obtain ⟨hα,hhot,I,hp,hgen⟩ := hA α.val α.property
    obtain ⟨x,y,he,hx,hw⟩ := N.latticeSite_origin _ hα
    rw [he] at hhot hgen
    obtain ⟨hl,hq⟩ := hs x y hw
    refine ⟨(x,y),he,hx,
      ⟨by exact_mod_cast hw.1.1,by exact_mod_cast hw.1.2⟩,
      ⟨by exact_mod_cast hw.2.1,by exact_mod_cast hw.2.2⟩,?_,?_⟩
    · intro i
      obtain ⟨p,hp',hlt,hv⟩ := N.prime_rows h hx hl hhot i
      exact ⟨p,hp',(le_max_right _ L).trans_lt hlt,hv⟩
    · rcases N.norm_prime_or_scalar hE h (le_max_left _ L) hc hgen hp hq with
          ⟨p,hpr,hlp,hv⟩ | ⟨p,hpr,hlp,hpx,hpy⟩
      · exact Or.inl ⟨p,hpr,(le_max_right _ L).trans_lt hlp,hv⟩
      · exact Or.inr ⟨p,hpr,(le_max_right _ L).trans_lt hlp,hpx,hpy⟩
  choose z hz using lift
  have hin : Function.Injective z := by
    intro α β he
    apply Subtype.ext
    rw [(hz α).1,(hz β).1,he]
  refine ⟨A.attach.image z,?_,(card_image_of_injective _ hin).trans card_attach⟩
  intro u hu
  obtain ⟨α,_,rfl⟩ := mem_image.mp hu
  exact (hz α).2

theorem mass_ready (hκ : 2 ≤ κ) {E : Type} [Field E] [NumberField E] {e : ZBasis (𝓞 E)}
    {D : Frame κ} {β : 𝓞 E} (N : NormPlane D.forms e)
    (hE : Module.finrank ℚ E = 2) (hβ : β^2=(disc D.forms:𝓞 E)) (ho : 0 < orient e β)
    (hc : Coordinates D.forms) (h : NormPlane.Prepared D N) :
    Mass D := by
  have hn := h.toFixed.nonzero hE
  have hNorm := h.toFixed.old_norm hE
  obtain ⟨H,hH,hb⟩ := N.site_bounds h.good
  obtain ⟨σ,τ,T,he,hw⟩ := window_estimate N h.good hE hβ ho hn hH
  obtain ⟨W,hW,hπ⟩ := angular_budget κ hE he _ h.toFixed.step_pos
  obtain ⟨C,Z₀,-,-,hcap⟩ := N.semiprime_cap hE h.good h.idx
  let A := (univ.sup fun i => height (N.rows i))+1
  have ha : 1 ≤ A := Nat.succ_pos _
  have hr (i : Fin κ) : height (N.rows i) ≤ A :=
    (Finset.le_sup (f:=fun i => height (N.rows i)) (mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨q,hq,P,hm⟩ := margin_at_common_scale e hE hκ A (N.bill D)
    (N.mainDenominator D W) C (h.toFixed.mainDenominator_pos hE hW)
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (((hm.and (h.toFixed.frame_controls hc ha hr q P)).and (h.genuine hE hW hπ P)).and
      (N.scaled_site h.good H (Ideal.absNorm (N.oldIdeal D))))
  have hst : 0 < scaleExponent κ := by have := (scaleExponent_ge κ); omega
  have hW' := h.toFixed.mainDenominator_pos hE hW
  refine ⟨H,scaleExponent κ,(N.mainDenominator D W / (216 * 2^κ)) / (2:ℝ)^(κ+1),hH,hst,by positivity,?_⟩
  intro L
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (h.good.real_bill (max N.index L))
  obtain ⟨Z₁,hZ₁⟩ := exists_nat_gt Z₀
  filter_upwards [eventually_ge_atTop (Z₁+H+B₀+R+2*A)] with n hn'
  let Z := H*n
  let B := Z^(scaleExponent κ) / H
  have hd : H ∣ Z := dvd_mul_right _ _
  have hscale : H*B = Z^(scaleExponent κ) := Nat.mul_div_cancel' (hd.trans (dvd_pow_self Z hst.ne'))
  have hsZ := Nat.le_self_pow hst.ne' Z
  have hZ' : n ≤ Z := Nat.le_mul_of_pos_left _ hH
  have hnB : n ≤ B := Nat.le_of_mul_le_mul_left
    (show H*n ≤ H*B by rw [hscale]; exact hsZ) hH
  have hB : 0 < B := by omega
  have hZ : R ≤ Z := by omega
  have hX : R ≤ Z^(scaleExponent κ) := by omega
  have hA : 2*A ≤ Z^(scaleExponent κ) := by omega
  have hZ₀ : Z₀ ≤ (Z:ℝ) := hZ₁.le.trans (by exact_mod_cast (by omega : Z₁ ≤ Z))
  have hlarge := (hR Z hZ).2 B hB hscale
  obtain ⟨⟨hm',ht⟩,hg⟩ := (hR (Z^(scaleExponent κ)) hX).1
  have hb' := hb B hB
  have hw' := hw B hB
  rw [hscale] at hb' hw'
  have hs := ht B hb' (fun x y hy => (hlarge x y hy).2)
  obtain ⟨Ω,hΩ⟩ := hg B A q hw' hb'
    (fun x y hy i => lt_of_le_of_lt (by positivity) ((hlarge x y hy).1 i)) hs
  let X := Z^(scaleExponent κ)
  let S := N.latticeSites D B X
  let g := N.coordinateGate D B A X
  let M := (smallCut P X).primesLE
  have hf := hcap Z hZ₀ (N.oldIdeal D) S g (modelWeight (N.rowFactors D) g X M) A q P
    hA hq hn hNorm (by
      intro α hα
      obtain ⟨x,y,hxy,hc',hy⟩ := N.latticeSite_origin (B:=B) (X:=X) α hα
      exact ⟨x,y,hxy,hc',(hlarge x y hy).1⟩) hs
  obtain ⟨U,hU,hcard⟩ := hm' S (N.oldIdeal D) N.rows (N.rowFactors D) g
    (NormPlane.sievePrimes D (smallCut P X)) M (smallCut P X) (NormPlane.rowDensity κ E)
    (fun d => (d:ℝ)^2 * angularLoss κ P X) Ω hn hNorm.le hs hΩ hf hA
  obtain ⟨s,hs',heq⟩ := lift_points N hE h.good (B:=B) (L:=L)
    (g:=g) (X:=X) hNorm
    (fun x y hw => hB₀ B (by omega) x y hw.1.1.le hw.1.2.le hw.2.1.le hw.2.2.le) U hU
  refine ⟨s,hs',?_⟩
  rw [heq]
  exact rescale H B X U.card _ hH (by positivity) (by omega) hscale hcard

theorem lift_refinement {k : ℕ} {F D : Frame k} (h : Refinement F D) (hm : Mass F) :
    Mass D := by
  obtain ⟨H,t,c,hH,ht,hc,hl⟩ := hm
  refine ⟨H,t,c,hH,ht,hc,?_⟩
  intro L
  filter_upwards [hl L] with n hn
  obtain ⟨s,hA,hcard⟩ := hn
  refine ⟨s,?_,hcard⟩
  intro z hz
  obtain ⟨hxy,hx,hy,hlin,hquad⟩ := hA z hz
  refine ⟨h.congr _ _ hxy,?_,?_,?_,?_⟩
  · rw [← h.u₀, ← h.u₁]
    exact hx
  · rw [← h.v₀, ← h.v₁]
    exact hy
  · rw [← h.forms, ← h.costs]
    exact hlin
  · rw [← h.forms, ← h.costs]
    exact hquad

theorem arbitrary_mass (hκ : 2 ≤ κ) (D : Frame κ) (hc : Coordinates D.forms) (h : Admissible D) :
    Mass D := by
  obtain ⟨E,_e,_n,e,hE,β,hβ,ho⟩ := radical h.regular
  obtain ⟨N⟩ := norm_plane h.regular hβ ho
  obtain ⟨F,hback,N',hr⟩ := N.prepare_frame h
  apply lift_refinement hback
  exact mass_ready hκ (D:=F) (β:=β) N' hE (by rw [hback.forms];exact hβ) ho
    (by rw [hback.forms];exact hc) hr

end ReciprocalSums.CrossKai
