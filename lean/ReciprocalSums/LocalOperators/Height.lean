import ReciprocalSums.LocalOperators.Placed
import ReciprocalSums.LocalOperators.Full
import ReciprocalSums.LocalOperators.Gap

/-! Every limiting relation of the actual strict two-variable
system is a left multiple of the distinguished sheet, subject to the one
remaining relative binary Euler bound. This concerns all rows, not a choice
of a square subsystem up to residual equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders ReciprocalSums.DescentCohomology.Stage
open PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Block

variable {K:IntermediateField ℚ AA} [NumberField K] {k d r:ℕ} {m ε:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup} {e₀:AA ≃ₐ[K] Ω K}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic} {z:K.fixingSubgroup}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]} {B W:Mat d}

def ScalarAt (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ) (r:ℕ) (F:K→+*ℚ_[2]) : Prop :=
  Euler (placed (outside ρ r S) F) (binary K)

theorem size_at (s:Sample k ε m) (he:Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad m) ⊆ S) (hθ:Visible K.fixingSubgroup S θ) (hψ:Signed r z ψ)
    (ht:StrictControl m ρ r S (ψ.comp ρ))
    (hr:0<cutSize r) {L:Set (Mat d)} (h:AtMatrix K m r S ρ θ ψ F d B L)
    (h0:ScalarAt ρ S r F) :
    Size m S ρ θ r ψ F=(2^cutSize r)^(d*(cutSize r+1)) := by
  obtain ⟨ht',hu,e,l,g,k',_,hres,_⟩:=h
  let a:=cutSize r
  let n:=16*a
  let u:=qθ ρ θ r
  let v:=ψ.comp ρ
  let I:=outside ρ r S
  let H:=height r
  have ha:0<a:=hr
  have h8:8≤n:=by unfold n;omega
  have hm:(m:K)≠0:=Rat.cast_ne_zero.mpr s.gates.1.ne'
  have hl:(m:K)≠1:=by exact_mod_cast s.gates.2.1.ne
  have hd:(-1:K)≠0:=by simp
  have hx:Continuous u:=(shave_cont _).comp (hθ.1.comp hc)
  have hy:Continuous v:=hψ.1.comp hc
  have hfull:Admits (placed I F) (orbit (m:=(m:K)) (D:= -1) u v ht' hu) :=
    placement hm hl hd hx hy ht' hu (inert s he hB hθ hψ ht' hu)
  have hlw (j:ℕ) (hj:1+(j+1)≤H) :
      Admits (placed I F) (micro (m:K) (-1) u v hj) :=
    placement hm hl hd hx hy (by omega:1+(0+1)≤H) hj
      (inert s he hB hθ hψ (by omega:1+(0+1)≤H) hj)
  obtain ⟨y,hy'⟩:=IsAlgClosed.exists_pow_nat_eq (ι K (m:K)) (by decide:0<2)
  obtain ⟨κ,hκ⟩:=cuts_exists hm
  have hdrop:Drops (m:K) (-1) (project v) I F n :=
    fun j hj _=>(ht (-1) (by simp) F n (room hu)).2 j hj
  have G:Guard (m:K) (-1) u v (placed I F) I F ht' hu :=
    ⟨ha,fun _ hi=>Or.inl hi,fun σ=>⟨σ,rfl⟩,hdrop,hfull,hlw,
      fun _ hj=>beam_euler hm hl hd hy' hκ h0 hlw hj⟩
  exact exact_size G hm hl hd h8 (by omega)
    (fun x=>(placed_rows ht' hu hfull x).1) (fun x=>(placed_rows ht' hu hfull x).2)
    e l hres.1

variable {ι₀:Type} {V:Ultrafilter ι₀} {p:ι₀→ℕ}
  {B₀ W₀:ι₀→Mat d} {R:ι₀→Set (Mat d)}

def OnRows (m:ℚ) (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ)
    (F:K→+*ℚ_[2]) (B:Mat d) (R:Set (Mat d)) : Prop :=
  ∃ (z:K.fixingSubgroup) (ψ:K.fixingSubgroup→*Digit (height r)),
    Signed r z ψ ∧ StrictControl m ρ r S (ψ.comp ρ) ∧ AtMatrix K m r S ρ θ ψ F d B R

theorem no_loss (s:Sample k ε m) (he:Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad m) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hr:∀ᶠ i in V,OnRows m ρ S θ (p i) F (B₀ i) (R i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) :
    ¬∃c:ℕ,0<c ∧ ∀ᶠ i in V,∀ψ:K.fixingSubgroup→*Digit (height (p i)),
      AtMatrix K m (p i) S ρ θ ψ F d (B₀ i) (R i) →
        Size m S ρ θ (p i) ψ F * 2^(cutSize (p i)*cutSize (p i)/c) <
          (2^cutSize (p i))^(d*(cutSize (p i)+1)) := by
  rintro ⟨c,_,h⟩
  obtain ⟨i,hi,hi',hi'',hi'''⟩:=(hr.and (h0.and (h.and (hp.eventually (eventually_gt_atTop 0))))).exists
  obtain ⟨w,ψ',hψ,ht,hm⟩:=hi
  have heq:=size_at s he hc hB hθ hψ ht hi''' hm hi'
  have hlt:=hi'' ψ' hm
  rw [heq] at hlt
  exact hlt.not_ge (Nat.le_mul_of_pos_right _ (by positivity))

theorem integral_fitting (s:Sample k ε m) (he:Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad m) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hr:∀ᶠ i in V,OnRows m ρ S θ (p i) F (B₀ i) (R i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) (hL:Tendsto B₀ V (𝓝 B))
    (hr':∀ᶠi in V,B₀ i∈R i) :
    Ideal.span (FullMinors V R)=Ideal.span {B.det} ∧
    ∀(W₀:ι₀→Mat d) (W:Mat d), Tendsto W₀ V (𝓝 W) → (∀ᶠ i in V,W₀ i∈R i) →
      ∃Q:Mat d,W=Q*B := by
  have h:=no_loss s he hc hB hθ hp hr h0
  exact ⟨(fitting_or_loss m S ρ θ F hp hL hr').resolve_right h,fun _ _ hw hy=>
    (divide_or_loss m S ρ θ F hp hL hw hy).resolve_right h⟩

end ReciprocalSums.DescentCohomology.Repair
end
