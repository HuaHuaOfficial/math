import ReciprocalSums.ModularForms.CrossHDiagonal

/-! The actual residual two-cocycle cut from the
diagonal of the lifting defect; it has the same unramified and strict
local conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.CrossPrime.Triad.Artin ReciprocalSums.CrossPrime.Triad.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {w i:ℕ}
theorem extracted (hi:Active a b d i) {x:Artin.Slot m D a b n} (hx:Shallow w x)
    (hy:Veiled d x) : ∃u:Beam m D w,
      ∀j,u.val 0 j=(2:ℕ)^depth a b (d+1) i • x.val i j := by
  have hz:∀j,(2:ℕ)^(depth a b (d+1) i+1) • x.val i j=0:=by
    rw [←active_loss hi]
    exact hy i
  exact ⟨trim w i _ x hx hz,trim_zero hx hz⟩

theorem residual (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1)≤h)
    (hi:Active a b d i) (hw:w≤n) {c:Γ K→Γ K→Artin.Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c) (hx:∀s t,Shallow w (c s t))
    (hy:∀s t,Veiled d (c s t)) :
    ∃u:Second R (micro m D ξ ζ hm),∀s t j,
      (u.val s t).val 0 j=(2:ℕ)^depth a b (d+1) i • (c s t).val i j := by
  choose u hu using fun s t=>extracted hi (hx s t) (hy s t)
  refine ⟨⟨u,⟨?_,?_,?_,?_⟩⟩,hu⟩
  · intro p
    filter_upwards [hc.near p] with q he
    apply beam_ext
    intro j
    rw [hu,hu,he]
  · intro s hs t hy'
    apply beam_ext
    intro j
    rw [hu,hc.strict s hs t hy']
    exact smul_zero _
  · intro s hs t
    constructor
    · apply beam_ext
      intro j
      rw [hu,(hc.inert s hs t).1]
      exact smul_zero _
    apply beam_ext
    intro j
    rw [hu,(hc.inert s hs t).2]
    exact smul_zero _
  intro s t r
  apply beam_ext
  intro j
  change (u s t).val 0 j+(u (s*t) r).val 0 j=
    (micro m D ξ ζ hm s (u t r)).val 0 j+(u s (t*r)).val 0 j
  rw [hu,hu,hu,active_move hi (hy t r) (hu t r) hw ht hn hm s j,←smul_add,←smul_add]
  exact congrArg (fun x:Artin.Slot m D a b n=>(2:ℕ)^depth a b (d+1) i • x.val i j)
    (hc.eqn s t r)

theorem amend (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1+7+1)≤h)
    (hi:Active a b d i) (hw:w+1+7≤n) (hl:7≤w) {c:Γ K→Γ K→Artin.Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c) (hx:∀s t,Shallow w (c s t))
    (hy:∀s t,Veiled d (c s t)) {I:Set (Γ K)} {F:K→+*ℚ_[2]}
    (hI:I⊆R.outside) (hF:∀s:Γ ℚ_[2],resGal F s∈R.strict)
    (hd:Drops m D (project ζ) I F n) (ha:Admits R (micro m D ξ ζ hm))
    (he:Euler R (micro m D ξ ζ (by omega:1+(w+1)≤h))) :
    ∃u:Γ K→Beam m D (w+1+7),ReciprocalSums.DescentCohomology.Block.One R u ∧ ∀s t j,
      (delta (micro m D ξ ζ hm) u s t).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (c s t).val i j := by
  obtain ⟨u,hu⟩:=residual ht hn (by omega:1+(w+1)≤h) hi (by omega) hc hx hy
  obtain ⟨f,hf,heq⟩:=promote hI hF hl hw hd hm ha he u
  refine ⟨f,hf,fun s t j=>?_⟩
  rw [heq]
  exact hu s t j

end ReciprocalSums.CrossPrime.Triad.Repair
end
