import ReciprocalSums.GaloisActions.CrossGTruth
import ReciprocalSums.GaloisActions.CrossGRelation

/-! Integral universal towers on the actual cubic at the same moving prime. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Artin ReciprocalSums.CrossPrime.Triad.Wires ReciprocalSums.CrossPrime.Triad.Relative ReciprocalSums.CrossPrime.Triad.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.DescentCohomology.Wires (plain)
open ReciprocalSums.ResidualRepresentations (outside divisors)
open PowerSeries Matrix ReciprocalSums.TameSymbols Residual ReciprocalSums.RayClassGroups
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open Filter NumberField Ideal
open ReciprocalSums.QuadraticOrders
open scoped Classical Topology

variable {a b n : ℕ}

section Algebra
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ} {I : Set (Γ K)}
    {F : K →+* ℚ_[2]} {J : Type} [Fintype J] [DecidableEq J]

def Presentation (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8) : Prop :=
  Nonempty (Soc m D s v I F a b n ≃+ Jet m D (pattern v) I F 8) ∧
  ∃ (l : J → ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (g k : J → J × Fin (b+1) → ℕ),
    Resolves (block e) g k l ∧ (sheet (block e) g k).map ReciprocalSums.DescentCohomology.Nine.residual=pencil e ∧
    ReciprocalSums.DescentCohomology.Nine.residual (sheet (block e) g k).det=X^Fintype.card J ∧
    Ideal.span (Artin.maximal l)=Ideal.span {(X:PS)^Fintype.card J}

theorem present (ha : 0 < a) (hn : 8≤n) (h : Drops m D v I F n)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (he : Test (pencil e)) : Presentation m D s v I F a b n e := by
  refine ⟨⟨leaf_equiv ha hn h⟩,?_⟩
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (one_ne_zero : (1:ZMod 2)≠0)
  let μ : ZMod 2 →+ ReciprocalSums.DescentCohomology.Dual.Circle := χ
  have hμ : Function.Injective μ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rcases (show ∀ y : ZMod 2, y=0 ∨ y=1 by decide) x with hz|hz
    · exact hz
    subst x
    exact (hχ hx).elim
  obtain ⟨l,hl⟩ := coordinate_exists (s:=s) (a:=a) (b:=b) hn h e μ
  have hv := coordinates_see hn h e μ l hl hμ
  let f (i : J) : ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n) :=
    (l i).comp U.toAddMonoidHom - ∑ j, (block e i j).val • l j
  have hf (i : J) (x : Cell m D s v I F a b n) :
      f i x=l i (U x) - (∑ j, (block e i j).val • l j x) := by
    change l i (U x) - (AddMonoidHom.eval x)
      (∑ j,(block e i j).val • l j)=_
    rw [map_sum]
    congr 1
  have hz (i : J) (x : Cell m D s v I F a b n) (hx : (2:ℕ) • x=0) (ht : T x=0) :
      f i x=0 := by
    rw [hf,sub_eq_zero]
    exact coordinates_step hn h e μ l hl i ⟨x,hx,ht⟩
  choose g k hg using fun i => ReciprocalSums.DescentCohomology.Dual.relation T l hv killed t_zero (f i) (hz i)
  have hp : (sheet (block e) g k).map ReciprocalSums.DescentCohomology.Nine.residual=pencil e := reduce_sheet _ _ _
  refine ⟨l,g,k,⟨probes_injective T l hv killed t_zero,
    ReciprocalSums.DescentCohomology.Dual.span T l hv killed t_zero,?_⟩,hp,?_,fitting l ha hn h e μ hl hμ he⟩
  · intro i x
    rw [←hg,hf]
    abel
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hp,exact_order]

end Algebra

variable {d r : ℕ} {α β : ℚ} {S : Finset ℕ}

theorem tame_height {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime)
    (h : ∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) :
    Tendsto (fun i => height (p i)) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h n] with i hi
  have he := (hp i).one_lt
  exact (Nat.prime_two.pow_dvd_iff_le_factorization
    (show p i-1≠0 by omega)).mp ((Nat.modEq_iff_dvd' he.le).mp hi.symm)

theorem room (hn : a+(n+1) ≤ height r) : n < 2^height r := by
  have hh (k : ℕ) : k < (2:ℕ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  exact lt_of_le_of_lt (by omega : n ≤ height r) (hh _)

section Mover
variable {K : IntermediateField ℚ AA} [NumberField K] {M : ℕ}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ψ : K.fixingSubgroup →* Digit (height r)}
    {z : K.fixingSubgroup} {δ : ZI}

/-- The size d' can depend on the moving prime and dyadic embedding.
The bound M and the dyadic direction cannot. -/
def Towers (K : IntermediateField ℚ AA) (M : ℕ) (α β : ℚ)
    (r : ℕ) (S : Finset ℕ) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (ψ : K.fixingSubgroup →* Digit (height r)) : Prop :=
  let u := qθ ρ θ r
  let v := ψ.comp ρ
  let I := outside ρ r S
  ∀ F : K →+* ℚ_[2], ∃ d' : ℕ, d' ≤ M ∧
    ∃ e : (Fin d' → ZMod 2) ≃ₗ[ZMod 2] Jet (α:K) (β:K) (pattern (project v)) I F 8,
      Test (pencil e) ∧
      ∀ a b n : ℕ, 0 < a → 8 ≤ n → ∀ (ht : a+(b+1)≤height r) (hu : a+(n+1)≤height r),
        Nonempty (Leaf (α:K) (β:K) u v I F a b n ≃+
          Relative.H (orbit (m:=(α:K)) (D:=(β:K)) u v ht hu) (ReciprocalSums.DescentCohomology.Wires.plain ρ r S) F) ∧
        Presentation (α:K) (β:K) (project u) (project v) I F a b n e ∧
        (∀ j:ℕ, 8*(a+b) ≤ j+1 → j≤n →
          rows (α:K) (β:K) (project u) (project v) I F a b n=
          rows (α:K) (β:K) (project u) (project v) I F a b j)

set_option maxHeartbeats 1000000 in
theorem lift (s : RadicalFrame α β) (he : Intertwines i ρ) (hc : Continuous ρ)
    (hρ : Function.Bijective ρ) (hS : ∀ p∈S, p.Prime ∧ ¬p∣2)
    (hB : divisors (bad α β) ⊆ S) (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ)
    (hθ : Visible K.fixingSubgroup S θ) (hψ : Signed r z ψ)
    (ht : StrictControl α β ρ r S (ψ.comp ρ))
    (hr : Realized K M α β r S ρ ψ) : Towers K M α β r S ρ θ ψ := by
  intro F
  obtain ⟨d',hd',e,_,_,h₀,_⟩ := hr F
  refine ⟨d',hd',e,h₀,?_⟩
  intro a b n ha hn ht' hu
  have h : Drops (α:K) (β:K) (project (ψ.comp ρ)) (outside ρ r S) F n :=
    fun j hj _ => (ht F n (room hu)).2 j hj
  exact ⟨⟨cohomology s he hc hρ hS hB hδ hb hθ hψ ht' hu⟩,
    present ha hn h e h₀,fun _ hj hk => Artin.stable hn h hj hk⟩

end Mover

def cutSize (r : ℕ) : ℕ := (height r - 1) / 17

theorem cutSize_grows {p : ℕ → ℕ} (hp : Tendsto (fun i => height (p i)) atTop atTop) :
    Tendsto (fun i => cutSize (p i)) atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hp.eventually (eventually_ge_atTop (17*n+1))] with i hi
  change 17*n+1 ≤ height (p i) at hi
  unfold cutSize
  omega

variable {K : IntermediateField ℚ AA}
    {ρ : Γ K →* K.fixingSubgroup}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {M : ℕ} {ψ : K.fixingSubgroup →* Digit (height r)}

/-- The matrix must literally arise from the integral relations on
characters of the normalized relative cohomology group at this prime. -/
def AtMatrix (K : IntermediateField ℚ AA) (α β : ℚ) (r : ℕ) (S : Finset ℕ)
    (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (ψ : K.fixingSubgroup →* Digit (height r)) (F : K →+* ℚ_[2])
    (d : ℕ) (B : Mat d) (R : Set (Mat d)) : Prop :=
  let u := qθ ρ θ r
  let v := ψ.comp ρ
  let I := outside ρ r S
  let a := cutSize r
  let n := 16*a
  ∃ (ht : a+(a+1)≤height r) (hu : a+(n+1)≤height r)
      (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] Jet (α:K) (β:K) (pattern (project v)) I F 8)
      (l : Fin d → ReciprocalSums.DescentCohomology.Dual.Char (Leaf (α:K) (β:K) u v I F a a n))
      (g k : Fin d → Fin d × Fin (a+1) → ℕ),
    Nonempty (Leaf (α:K) (β:K) u v I F a a n ≃+
      Relative.H (orbit (m:=(α:K)) (D:=(β:K)) u v ht hu) (ReciprocalSums.DescentCohomology.Wires.plain ρ r S) F) ∧
    Resolves (block e) g k l ∧ B=sheet (block e) g k ∧ B.map ReciprocalSums.DescentCohomology.Nine.residual=pencil e ∧
    Ideal.span (Artin.maximal l)=Ideal.span {(X:PS)^d} ∧
    R={ Y : Mat d | ∀ i, IntegralRow l (Y i) } ∧
    rows (α:K) (β:K) (project u) (project v) I F a a n=
      rows (α:K) (β:K) (project u) (project v) I F a a (n-1)

theorem Towers.matrix (ht : Towers K M α β r S ρ θ ψ) (hr : 0<cutSize r)
    (F : K →+* ℚ_[2]) :
    ∃ d ≤ M, ∃ (B : Mat d) (R : Set (Mat d)),
      AtMatrix K α β r S ρ θ ψ F d B R ∧ Valid R B ∧ ReciprocalSums.DescentCohomology.Nine.residual B.det=X^d := by
  let a := cutSize r
  change 0 < a at hr
  have ha : a+(a+1) ≤ height r := by unfold a cutSize at *; omega
  have hu : a+(16*a+1) ≤ height r := by unfold a cutSize at *; omega
  obtain ⟨d,hd,e,_,h⟩ := ht F
  obtain ⟨hco,⟨_,l,g,k,hg,hp,hδ,hfit⟩,hst⟩ := h a a (16*a) hr (by omega) ha hu
  rw [Fintype.card_fin] at hδ hfit
  let R := { Y : Mat d | ∀ i, IntegralRow l (Y i) }
  exact ⟨d,hd,sheet (block e) g k,R,
    ⟨ha,hu,e,l,g,k,hco,hg,rfl,hp,hfit,rfl,hst (16*a-1) (by omega) (by omega)⟩,
    ⟨sheet_relation l hg,fun Y hY => order_integral l hfit Y hY⟩,hδ⟩


end ReciprocalSums.CrossPrime.Triad.Stage
