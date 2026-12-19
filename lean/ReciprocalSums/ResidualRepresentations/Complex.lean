import ReciprocalSums.ResidualRepresentations.Geom

/-!
# The degree-one terms of the strict complex at finite precision

The second coordinate keeps the trivialization at one dyadic place.
Cochains are represented by arbitrary sequences, with all tails beyond
the indicated degree killed in the resulting quotient.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {n j : ℕ}
    {P : Γ K → PS} {F : K →+* ℚ_[2]} {I : Set (Γ K)}

theorem turn_add (P : Γ K → PS) (σ : Γ K) (v w : Vector m D) (i : ℕ) :
    turn P σ (v+w) i=turn P σ v i+turn P σ w i := by
  simp only [turn,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]

theorem turn_zero (P : Γ K → PS) (σ : Γ K) (i : ℕ) :
    turn P σ (0 : Vector m D) i=0 := by simp [turn]

theorem boundary_add (P : Γ K → PS) (σ : Γ K) (v w : Vector m D) (i : ℕ) :
    boundary P (v+w) σ i=boundary P v σ i+boundary P w σ i := by
  rw [boundary,turn_add,Pi.add_apply,boundary,boundary]
  abel

theorem vector_self (x : fiber m D) : -x=x :=
  eq_neg_of_add_eq_zero_left (show x+x=0 from Subtype.ext x.property) |>.symm

abbrev Terms (m D : K) := (Γ K → Vector m D) × Vector m D

theorem terms_self (x : Terms m D) : -x=x :=
  Prod.ext (funext (fun _ => funext (fun _ => vector_self _)))
    (funext (fun _ => vector_self _))

def cycles (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :
    AddSubgroup (Terms m D) where
  carrier := {x | Cocycle n P x.1 ∧
    (∀ τ ∈ I, ∀ i ≤ n, x.1 τ i=0) ∧
    (∀ σ, ∀ i ≤ n, x.1 (resGal F σ) i=boundary P x.2 (resGal F σ) i)}
  zero_mem' := by
    refine ⟨fun i _ => ⟨fun _ => Eventually.of_forall (fun _ => rfl),?_⟩,
      fun _ _ _ _ => rfl,?_⟩
    · intro σ τ
      exact (show 0=0+turn P σ (0 : Vector m D) i by rw [turn_zero,zero_add])
    intro σ i _
    change 0=boundary P (0 : Vector m D) _ _
    rw [boundary,turn_zero,Pi.zero_apply,sub_zero]
  add_mem' := by
    rintro x y ⟨hx,ux,tx⟩ ⟨hy,uy,ty⟩
    refine ⟨fun i h => ⟨?_,?_⟩,?_,?_⟩
    · intro σ
      filter_upwards [(hx i h).1 σ,(hy i h).1 σ] with τ ht hu
      exact congrArg₂ (·+·) ht hu
    · intro σ τ
      change x.1 (σ*τ) i+y.1 (σ*τ) i=x.1 σ i+y.1 σ i+turn P σ (x.1 τ+y.1 τ) i
      rw [(hx i h).2,(hy i h).2,turn_add]
      abel
    · intro τ hτ i hi
      change x.1 τ i+y.1 τ i=0
      rw [ux τ hτ i hi,uy τ hτ i hi,zero_add]
    intro σ i hi
    change x.1 (resGal F σ) i+y.1 (resGal F σ) i=boundary P (x.2+y.2) _ _
    rw [boundary_add,tx σ i hi,ty σ i hi]
  neg_mem' := by intro x hx; rwa [terms_self]

def boundaries (m D : K) (P : Γ K → PS) (n : ℕ) : AddSubgroup (Terms m D) where
  carrier := {x | ∀ σ, ∀ i ≤ n, x.1 σ i=boundary P x.2 σ i}
  zero_mem' := by
    intro σ i _
    change 0=boundary P (0 : Vector m D) _ _
    rw [boundary,turn_zero,Pi.zero_apply,sub_zero]
  add_mem' := by
    intro x y hx hy σ i hi
    change x.1 σ i+y.1 σ i=boundary P (x.2+y.2) _ _
    rw [boundary_add,hx σ i hi,hy σ i hi]
  neg_mem' := by intro x hx; rwa [terms_self]

abbrev StrictH1 (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :=
  ↥(cycles m D P I F n) ⧸ (boundaries m D P n).addSubgroupOf (cycles m D P I F n)

end ReciprocalSums.ResidualRepresentations
