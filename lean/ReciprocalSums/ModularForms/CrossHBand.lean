import ReciprocalSums.ModularForms.CrossHCharges

/-! Specialize the common integral sheet to the moving genuine stage. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.CrossPrime.Triad.Stage ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.CrossPrime.Triad.Relative (Leaf)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups (height)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Scarcity (Axis Pencil)
open ReciprocalSums.DescentCohomology.Radial (Slide Room run)

section Local
variable {a b:ℕ} {J:Type} [Fintype J]
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {c:ℕ}

theorem cell_slide [DecidableEq J] {A:Axis J} {l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b c)}
    (ha:∀j,IntegralRow l (Pencil A j)) :
    Slide a b Artin.T Artin.U l A:=by
  refine ⟨fun x=>by rw [commute],fun i x=>?_⟩
  have hh:=ha i x
  simp only [Pencil,Matrix.sub_apply,map_sub,Finset.sum_sub_distrib,sub_eq_zero] at hh
  rw [Finset.sum_eq_single i] at hh
  · simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,paired_U] at hh
    simpa only [RingHom.mapMatrix_apply,Matrix.map_apply,paired_put] using hh
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
end Local

variable {n d e:ℕ}
variable {K:IntermediateField ℚ AA} {r:ℕ} {α β:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}

abbrev StageCell (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) :=
  let a:=cutSize r
  Leaf (α:K) (β:K) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a a (16*a)

def WindowAt (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2])
    (L:Mat d) (n e:ℕ) : Prop :=
  let Q:=StageCell α β S ρ θ r ψ F
  Room Q Artin.T Artin.U L n e (cutSize r)

theorem moving_window {B L:Mat d} {R:Set (Mat d)}
    (h:AtMatrix K α β r S ρ θ ψ F d B R)
    (hm:Size α β S ρ θ r ψ F=(2^cutSize r)^(d*(cutSize r+1)))
    (hf:Fold e (2^n*e) 0 B L)
    (ht:2^n*e≤cutSize r):
    WindowAt α β S ρ θ r ψ F L n e:=by
  obtain ⟨A,hA⟩:=ReciprocalSums.CrossPrime.Triad.Watch.at_linear h
  have hb:B=Pencil (axle B):=by rw [hA,axle_pencil]
  obtain ⟨_,_,_,l,_,_,_,hR,heq,_⟩:=h
  have hle:e≤cutSize r:=le_trans (Nat.le_mul_of_pos_left _ (by positivity:0<2^n)) ht
  have ha:∀i,IntegralRow l (Pencil (axle B) i):=by rw [←hb,heq];exact sheet_relation l hR
  exact run hf Artin.killed Artin.t_zero hR.1 hm (cell_slide ha) hle (Nat.le_succ_of_le ht)

theorem all_windows {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (p i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K α β (p i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size α β S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1)))
    (hl:Tendsto B V (𝓝 L)) (n e:ℕ):
    ∀ᶠ i in V,WindowAt α β S ρ θ (p i) (φ i) F L n e:=by
  filter_upwards [hb,hp.eventually (eventually_ge_atTop (2^n*e)),
    ReciprocalSums.DescentCohomology.Limit.freeze hl e (2^n*e) 0] with i hi hti hfi
  exact moving_window hi.1 hi.2.2 hfi hti

end ReciprocalSums.CrossPrime.Triad.Radial

end
