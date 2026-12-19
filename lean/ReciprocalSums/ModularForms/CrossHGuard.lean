import ReciprocalSums.ModularForms.CrossHDivide


/-! Eight u places buy one simultaneous diagonal of
T-degree and 2-adic precision. At each step the lower digits of the
chosen seed at the last T position are unchanged. -/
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
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} {w:ℕ}

structure Guard (m D:K) (ξ ζ:Γ K→*Digit h) (R:Window (Γ K))
    (I:Set (Γ K)) (F:K→+*ℚ_[2]) (ht:a+(b+1)≤h) (hu:a+(n+1)≤h) : Prop where
  ha : 0<a
  hi : I⊆R.outside
  hf : ∀s:Γ ℚ_[2],resGal F s∈R.strict
  drop : Drops m D (project ζ) I F n
  full : Admits R (orbit (m:=m) (D:=D) ξ ζ ht hu)
  low : ∀j:ℕ,∀hj:1+(j+1)≤h,Admits R (micro m D ξ ζ hj)
  bound : ∀j:ℕ,∀hj:1+(j+1)≤h,Euler R (micro m D ξ ζ hj)

variable [CharZero K] {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  (g:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠D) (hd:D≠0)
include g hm hl hd

theorem raise_digit {c:Γ K→Γ K→Artin.Slot m D a b n}
    (hc:Two R (orbit ξ ζ ht hn) c)
    (hx:∀s t,Shallow w (c s t)) (hy:∀s t,Veiled d (c s t))
    (hw:7≤w) (hg:w+1+7≤n) :
    ∃z:Γ K→Artin.Slot m D a b n,ReciprocalSums.DescentCohomology.Block.One R z ∧ (∀s,Shallow (w+1+7) (z s)) ∧
      (∀s,Veiled d (z s)) ∧ ∀s t,Veiled (d+1) ((c-delta (orbit ξ ζ ht hn) z) s t) := by
  have ha:=g.ha
  have hM:1+(w+1+7+1)≤h:=by omega
  have get (i:ℕ) : ∃u:Γ K→Beam m D (w+1+7),ReciprocalSums.DescentCohomology.Block.One R u ∧
      (Active a b d i → ∀s t j,(delta (micro m D ξ ζ hM) u s t).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (c s t).val i j) := by
    by_cases hi:Active a b d i
    · obtain ⟨u,hu,he⟩:=amend ht hn hM hi hg hw hc hx hy g.hi g.hf g.drop
        (g.low _ hM) (g.bound _ _)
      exact ⟨u,hu,fun _=>he⟩
    exact ⟨0,ReciprocalSums.DescentCohomology.Block.One.zero _,fun h'=>False.elim (hi h')⟩
  choose u hu using get
  obtain ⟨z,hz,hsh,hv,hz'⟩:=raise_rows hm hl hd a b d n hg u (fun i=>(hu i).1)
  refine ⟨z,hz,hsh,hv,?_⟩
  intro s t i j
  change (2:ℕ)^depth a b (d+1) i • ((c s t).val i j-
      (delta (orbit ξ ζ ht hn) z s t).val i j)=0
  rw [smul_sub,sub_eq_zero]
  by_cases hib:i≤b
  · by_cases hi:Active a b d i
    · exact ((hu i).2 hi s t j).symm.trans
        (active_delta hv hi (hz' i hi hib) hg ht hn hM s t j)
    rw [loss_none hi,hy s t]
    have hf : Veiled d (delta (orbit ξ ζ ht hn) z s t) := by
      intro k q
      rw [delta_apply]
      change (2:ℕ)^depth a b d k • ((z s).val k q+(orbit ξ ζ ht hn s (z t)).val k q-
        (z (s*t)).val k q)=0
      rw [smul_sub,smul_add,hv s,hv (s*t),zero_add,sub_zero,
        ←view_scale,←map_nsmul,orbit_apply,wave_apply]
      apply Finset.sum_eq_zero
      intro e _
      have hk:depth a b d (k+e)≤depth a b d k:=by unfold depth;omega
      have hx':∀r,((2:ℕ)^depth a b d k • z t).val (k+e) (q+r)=0:=fun r=>by
        rw [view_scale]
        exact pow_raise hk (hv t _ _)
      simp only [hx',act_zero,nsmul_zero,Finset.sum_const_zero]
    exact (hf i j).symm
  have hbi:b < i:=Nat.lt_of_not_ge hib
  rw [(c s t).property.2 i j (Or.inl hbi),
    (delta (orbit ξ ζ ht hn) z s t).property.2 i j (Or.inl hbi)]

theorem advance (hd':0<d) (hs:8*(d+1)≤n+1) {f:Γ K→Artin.Slot m D a b n}
    (hf:ReciprocalSums.DescentCohomology.Block.One R f) (hw:∀s,Shallow (8*d-1) (f s))
    (hv:∀s t,Veiled d (delta (orbit ξ ζ ht hn) f s t)) :
    ∃y:Γ K→Artin.Slot m D a b n,ReciprocalSums.DescentCohomology.Block.One R y ∧ (∀s,Shallow (8*(d+1)-1) (y s)) ∧
      (∀s t,Veiled (d+1) (delta (orbit ξ ζ ht hn) y s t)) ∧
      ∀s j,(2:ℕ)^(a-1) • (y s).val b j=(2:ℕ)^(a-1) • (f s).val b j := by
  obtain ⟨z,hz,hu,hve,hz'⟩:=raise_digit g hm hl hd (ReciprocalSums.DescentCohomology.Block.One.delta_two g.full hf)
    (shallow_delta hw ht hn) hv (by omega) (by omega)
  refine ⟨f-z,hf.sub hz,fun s=>((hw s).mono (by omega)).sub ((hu s).mono (by omega)),
    by rw [map_sub];exact hz',?_⟩
  intro s j
  change (2:ℕ)^(a-1) • ((f s).val b j-(z s).val b j)=_
  rw [smul_sub,pow_raise (show depth a b d b≤a-1 by unfold depth;omega) (hve s b j),
    sub_zero]

end ReciprocalSums.CrossPrime.Triad.Repair
end
