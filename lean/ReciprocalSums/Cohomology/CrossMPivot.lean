import ReciprocalSums.Cohomology.CrossMPair
import ReciprocalSums.Cohomology.CrossMTame
import ReciprocalSums.DescentCohomology.CTPivot

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower PowerSeries NumberField
open ReciprocalSums.DescentCohomology.First (away Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift ReciprocalSums.DescentCohomology.Glue
open ReciprocalSums.DescentCohomology.Spread (Channels Added stack Stack twistBlock)
open scoped Classical

variable {K K₁ : IntermediateField ℚ AA} [NumberField K₁] {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    {Q : OddPlaces K₁ N → Ideal ZI} {g : OddPlaces K₁ N → Γ K}
    {e : OddPlaces K₁ N → OddPlaces K₁ N} {r : Γ K}
    {s v : Γ K → ℕ} {σ τ : Bool → Γ K}
    {A : Axes (Geom m₀ m₁)} {L : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁)}

def oldProbe (g : OddPlaces K₁ N → Γ K) (L : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁))
    (j : ReciprocalSums.DescentCohomology.Cycle.Axis K₁ N) : ReciprocalSums.DescentCohomology.Dual.Char (Strict m₀ m₁ ρ s v I F a b n) :=
  eval (g j.2) (L (cond j.1 1 0))

def newProbe (τ : Bool → Γ K) (L : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁)) :
    Added → ReciprocalSums.DescentCohomology.Dual.Char (Strict m₀ m₁ ρ s v I F a b n) :=
  Sum.elim (fun j => eval (τ false) (L j)) (fun j => eval (τ true) (L j))

def head (A : Axes (Geom m₀ m₁)) (ρ : Γ K →* K.fixingSubgroup)
    (s : Γ K → ℕ) (p : ℕ) (σ : Γ K) : Matrix (Fin 2) (Fin 2) Sheet :=
  twistBlock (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) (ρ σ).val) (s σ) p

local notation "clock" => ReciprocalSums.DescentCohomology.Artin.project (dir ρ θ d)
local notation "grid" => Strict m₀ m₁ ρ clock v (away ρ (N*p)) F a (b+1) n
local notation "shift" => shifts m₀ m₁ ρ clock v (away ρ (N*p)) F a (b+1) n

theorem old_read (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L)
    (x : Strict m₀ m₁ ρ s v I F a b n) (hy : ∀ j, oldProbe g L j x=0)
    (j : OddPlaces K₁ N) : x.val (g j) 0 0=0 := by
  apply hL.detect (x.property.1 _ _ _)
  intro t
  fin_cases t
  · exact hy (false,j)
  exact hy (true,j)

theorem new_off (z : RadicalFrame m₀ m₁) (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L)
    (x : grid) (hu : U x=0)
    (ht : ∀ j i, i≤b+1 → newProbe τ L j ((T^i) x)=0) :
    ∀ t∈away ρ N, x.val t=0 := by
  refine pair_zero z hθ ho hb h hL x hu ?_
  rintro (_|_) j i hi
  · exact ht (.inl j) i hi
  exact ht (.inr j) i hi

theorem observes (z : RadicalFrame m₀ m₁) (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hw : ReciprocalSums.DescentCohomology.Label.Tests ρ (bit ρ θ) N F Q g)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L) :
    ReciprocalSums.DescentCohomology.Wing.Sees shift (Sum.elim (oldProbe g L) (newProbe τ L)) := by
  intro x hh ht hu hy
  refine pair_injective z he hc hθ hd hN hs hz hw hh hu ht ?_ (old_read hL x
    (fun j => hy (.inl j)))
  refine new_off z hθ ho hb h hL x hu ?_
  intro j i _
  cases i with
  | zero =>
    rw [pow_zero]
    exact hy (.inr j)
  | succ i =>
    change T x=0 at ht
    rw [pow_succ, mul_apply_eq_comp, ht, map_zero, map_zero]

theorem old_row [Fintype (OddPlaces K₁ N)] [DecidableEq (OddPlaces K₁ N)]
    (z : RadicalFrame m₀ m₁) (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : ReciprocalSums.DescentCohomology.Label.Deck r ρ (bit ρ θ) N F Q g e)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L)
    (i : ReciprocalSums.DescentCohomology.Cycle.Axis K₁ N) (x : grid) (hu : U x=0) (hx : (2:ℕ) • x=0)
    (ht : ∀ j l, l≤b+1 → newProbe τ L j ((T^l) x)=0) :
    ReciprocalSums.DescentCohomology.Wing.row shift (oldProbe g L) (pivot (ReciprocalSums.DescentCohomology.Cycle.sheet e) i) x=0 := by
  refine row_pivot _ _ _ _ _ ?_
  have ho' := new_off z hθ ho hb h hL x hu ht
  have hq := pair_relation z he hc hθ hd hN hs hz hw hx hu ho' i.2
  change L (cond i.1 1 0) (x.val (g (e i.2)) 0 0)=L (cond i.1 1 0) (x.val (g i.2) 0 0)+
    L (cond i.1 1 0) ((T x).val (g i.2) 0 0)
  rw [hq,map_add,t_apply]

variable [Fintype (OddPlaces K₁ N)] [DecidableEq (OddPlaces K₁ N)]


def Hinged (m₀ m₁ : ℚ) (A : Axes (Geom m₀ m₁)) (L : Fin 2 → ReciprocalSums.DescentCohomology.Dual.Char (Geom m₀ m₁))
    (ρ : Γ K →* K.fixingSubgroup) (F : K →+* ℚ_[2]) (p a b n : ℕ)
    (s v : Γ K → ℕ) (σ τ : Bool → Γ K) (g : OddPlaces K₁ N → Γ K) : Prop :=
  let D := shifts m₀ m₁ ρ s v (away ρ (N*p)) F a b n
  Stack (V:=Fin 2) D (oldProbe g L) (newProbe τ L) (fun t => head A ρ s p (σ t))

set_option maxHeartbeats 700000 in
theorem matching (z : RadicalFrame m₀ m₁) (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : ReciprocalSums.DescentCohomology.Label.Tests ρ (bit ρ θ) N F Q g)
    (hw' : ReciprocalSums.DescentCohomology.Label.Deck r ρ (bit ρ θ) N F Q g e)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L)
    (hk : ∀ x : grid, (2:ℕ) • x=0 → T x=0 → (U^4) x=0) :
    Hinged m₀ m₁ A L ρ F p a (b+1) n clock v σ τ g := by
  let H : ReciprocalSums.DescentCohomology.Cycle.Axis K₁ N → ReciprocalSums.DescentCohomology.Dual.Char grid := oldProbe g L
  let P : Added → ReciprocalSums.DescentCohomology.Dual.Char grid := newProbe τ L
  let B := fun t => head A ρ clock p (σ t)
  have hv : ReciprocalSums.DescentCohomology.Wing.Sees shift (Sum.elim H P) :=
    observes z he hc hθ hd hN hs hz hw ho hb h hL
  have hh : ∀ j x, U x=0 → ReciprocalSums.DescentCohomology.Wing.row shift P
      (Matrix.fromBlocks (B false) 0 0 (B true) j) x=0 := by
    intro j x hu
    apply row_blocks shift (fun t => eval (τ false) (L t))
      (fun t => eval (τ true) (L t)) (B false) (B true) x _ _ j
    · exact pair_rows z he hc hθ ho hb h hL x hu false
    exact pair_rows z he hc hθ ho hb h hL x hu true
  exact stack (V:=Fin 2) shift H P B (ReciprocalSums.DescentCohomology.Cycle.sheet e) (ReciprocalSums.DescentCohomology.Cycle.sheet_sq hw'.1) hv hk
    (old_row z he hc hθ hd hN hs hz hw' ho hb h hL) hh

open ReciprocalSums.Primary
variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {δ α x₀ : 𝓞 K} {γ : GI} {j l : ℕ}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit l}
    [Fact p.Prime] {f : 𝓞 K →+* ZMod p}

set_option maxHeartbeats 900000 in
theorem arithmetic (z : RadicalFrame m₀ m₁)
    (hψ : Signed p w ψ) (hop : IsOpen (K.fixingSubgroup : Set GI))
    (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) (eN : N=∏ q ∈ S,q)
    (hp : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x₀)
    (hb : ScalarBound f (ψ.comp ρ)) (hj : j+4<2^l)
    (hd : 2≤d) (hN : N≠0) (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : ReciprocalSums.DescentCohomology.Label.Tests ρ (bit ρ θ) N F Q g)
    (hw' : ReciprocalSums.DescentCohomology.Label.Deck r ρ (bit ρ θ) N F Q g e)
    (ho : ¬p∣2) (hg : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : ReciprocalSums.DescentCohomology.Transverse.Rule A a L) :
    Hinged m₀ m₁ A L ρ F p a (b+1) (j+4) clock (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) σ τ g :=
  matching z he hc hθ hd hN hs hz hw hw' ho hg h hL
    (tame_four z hψ hop he hc hθ hS eN hp hb hj)
end ReciprocalSums.CrossPrime.Triad.Spread
