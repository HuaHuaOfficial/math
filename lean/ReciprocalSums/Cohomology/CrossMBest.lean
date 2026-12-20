import ReciprocalSums.Cohomology.CrossMTip
import ReciprocalSums.Cohomology.CrossMBoth
import ReciprocalSums.Cohomology.CrossMBoard
import ReciprocalSums.DescentCohomology.CTBest

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Best
open ReciprocalSums.DescentCohomology.Best (Tight)
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Glue ReciprocalSums.DescentCohomology.Tip ReciprocalSums.DescentCohomology.Wing ReciprocalSums.TameSymbols PowerSeries
open scoped Classical

variable {J M : Type} [Fintype J] [DecidableEq J] [AddCommGroup M]
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.First (away Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Spread (Channels Added)
open ReciprocalSums.CrossPrime.Triad.Spread ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift ReciprocalSums.CrossPrime.Triad.Stage
open NumberField ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Tower

variable {K L : IntermediateField ℚ AA} [NumberField L]
    {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {k d N p a b c n : ℕ} {ε m₀ m₁ : ℚ} {S : Finset ℕ}
    [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    {σ τ : Bool → Γ K} {g : OddPlaces L N → Γ K}
    {A : Axes (Geom m₀ m₁)} {l : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁)}
    {F : K →+* ℚ_[2]} {v : Γ K → ℕ}

def surface (m₀ m₁ : ℚ) (l : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁)) (ρ : Γ K →* K.fixingSubgroup)
    (F : K →+* ℚ_[2]) (p a b n : ℕ)
    (s v : Γ K → ℕ) (τ : Bool → Γ K) (g : OddPlaces L N → Γ K) : Prop :=
  let D := Spread.shifts m₀ m₁ ρ s v (away ρ (N*p)) F a b n
  let probes : Channels L N → ReciprocalSums.DescentCohomology.Dual.Char (Spread.Strict m₀ m₁ ρ s v (away ρ (N*p)) F a b n) :=
    Sum.elim (oldProbe g l) (newProbe τ l)
  Tight D probes (Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L N)+16)

section K0
variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] {δ ω : 𝓞 K}

theorem attain (z : RadicalFrame m₀ m₁)
    (he : ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hK : K.fixingSubgroup.index=2)
    (hop : IsOpen (K.fixingSubgroup : Set GI)) (hz : Separated ρ F)
    (hl : ReciprocalSums.DescentCohomology.First.Cut ρ (bit ρ θ) L) (hd : d.Prime) (hm : d%16=7)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hN : N≠0) (hp : p.Prime) (ho : ¬p∣2) (hp' : ¬p∣d) (hf : ¬p∣N)
    (hfr : AbsoluteFrob p (ρ (σ false)).val)
    (ht : θ (ρ (σ true))=(θ (ρ (σ false)))⁻¹)
    (hv : shave 3 (θ (ρ (σ false)))=Multiplicative.ofAdd 4)
    (ha : 0<a) (hB : 3≤b) (hc : 3≤c)
    (h : Hinged m₀ m₁ A l ρ F p a b n (Artin.project (dir ρ θ c)) v σ τ g) :
    surface m₀ m₁ l ρ F p a b n (Artin.project (dir ρ θ c)) v τ g := by
  let s := Artin.project (dir ρ θ c)
  let D := Spread.shifts m₀ m₁ ρ s v (away ρ (N*p)) F a b n
  let H : ReciprocalSums.DescentCohomology.Cycle.Axis L N → ReciprocalSums.DescentCohomology.Dual.Char (Spread.Strict m₀ m₁ ρ s v (away ρ (N*p)) F a b n) := oldProbe g l
  let P : Added → ReciprocalSums.DescentCohomology.Dual.Char (Spread.Strict m₀ m₁ ρ s v (away ρ (N*p)) F a b n) := newProbe τ l
  let B := fun w => head A ρ s p (σ w)
  have h₀ (w : Bool) : edge (B w).det=
      ReciprocalSums.DescentCohomology.Turn.turn (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) (ρ (σ w)).val)
        (ReciprocalSums.DescentCohomology.Turn.exponent c (θ (ρ (σ w)))) p := rfl
  have hx : ReciprocalSums.DescentCohomology.Tip.Start 16 (under (edge (B false).det)*under (edge (B true).det)) := by
    rw [h₀,h₀,ht]
    exact Tip.marked_pair z A _ _ ho hp hc hv
  obtain ⟨hs,hr⟩ := capstone D H P B h hx
  refine ⟨hs,?_,hr⟩
  intro V hV
  rw [show Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L N)=2*Nat.card (OddPlaces L N) by
    change Fintype.card (Bool × OddPlaces L N)=_
    rw [Fintype.card_prod,Fintype.card_bool,Nat.card_eq_fintype_card]]
  exact board_volume he hρ hθ hK hop hz (show 2≤c by omega) hl hd hm hδ hw hb hN hp ho hp' hf _
    hfr (fourth hv) ha hB z (Sum.elim H P) hs V hV

end K0

variable {u γ : GI} {ψ : K.fixingSubgroup →* Digit (height p)}


def stage (A : Axes (Geom m₀ m₁)) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (F : K →+* ℚ_[2]) (g : OddPlaces L N → Γ K) (u : GI)
    (p : ℕ) (γ : GI) (ψ : K.fixingSubgroup →* Digit (height p)) : Prop :=
  ∃ σ τ : Bool → Γ K, Pair p ρ σ τ ∧ (ρ (σ false)).val=γ ∧
    (ρ (σ true)).val=u*γ*u⁻¹ ∧ θ (ρ (σ true))=(θ (ρ (σ false)))⁻¹ ∧
    ∀ a, 0<a → ∃ l : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁), ReciprocalSums.DescentCohomology.Transverse.Rule A a l ∧
    ∀ b c j : ℕ, 3≤b → 3≤c → j+4<2^height p →
      surface m₀ m₁ l ρ F p a b (j+4) (Artin.project (dir ρ θ c)) (Artin.project (ψ.comp ρ)) τ g

theorem same_pair [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] {δ ω : 𝓞 K}
    (z : RadicalFrame m₀ m₁) (he : ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hK : K.fixingSubgroup.index=2)
    (hop : IsOpen (K.fixingSubgroup : Set GI)) (hz : Separated ρ F)
    (hl : ReciprocalSums.DescentCohomology.First.Cut ρ (bit ρ θ) L) (hd : d.Prime) (hm : d%16=7)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hN : N≠0) (hp : p.Prime) (ho : ¬p∣2) (hp' : ¬p∣d) (hf : ¬p∣N)
    (hfr : AbsoluteFrob p γ) (y : K.fixingSubgroup) (hy : y.val=γ)
    (hv : shave 3 (θ y)=Multiplicative.ofAdd 4)
    (h : Faces A ρ θ F g u p γ ψ) :
    stage A ρ θ F g u p γ ψ := by
  obtain ⟨σ,τ,hP,h₁,h₂,h₃,hv'⟩ := h
  refine ⟨σ,τ,hP,h₁,h₂,h₃,fun a ha => ?_⟩
  obtain ⟨l,hl',h₀⟩ := hv' a
  refine ⟨l,hl',fun b c j hB hc hj => ?_⟩
  have H := h₀ (b-1) c j (by omega) hj
  rw [Nat.sub_add_cancel (show 1≤b by omega)] at H
  have hy' : ρ (σ false)=y := Subtype.ext (h₁.trans hy.symm)
  rw [←hy'] at hv
  rw [←h₁] at hfr
  exact attain z he hρ hθ hK hop hz hl hd hm hδ hw hb hN hp ho hp' hf hfr h₃ hv ha hB hc H
end ReciprocalSums.CrossPrime.Triad.Best
