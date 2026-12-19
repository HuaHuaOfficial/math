import ReciprocalSums.DescentCohomology.CTTruth
import ReciprocalSums.DescentCohomology.CTRelation

/-!
# Same sample, moving primes, genuine strict two-variable cohomology

A single sequence works for every fixed Artin precision. The size bound
is chosen before the moving prime or the dyadic embedding. At every
allowable stage the span of the maximal minors of ALL dual relations
after reduction modulo (2,t) is exactly (u^d) for some d in that bound.
No identification with the H² determinant of a perfect integral global
Selmer complex is needed or asserted.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open scoped Classical Topology

variable {a b n : ℕ}

section Algebra
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ} {I : Set (Γ K)}
    {F : K →+* ℚ_[2]} {J : Type} [Fintype J] [DecidableEq J]

def Presentation (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8) : Prop :=
  Nonempty (Soc m D s v I F a b n ≃+ Jet m D (pattern v) I F 8) ∧
  ∃ (l : J → Dual.Char (Cell m D s v I F a b n)) (g k : J → J × Fin (b+1) → ℕ),
    Resolves (block e) g k l ∧ (sheet (block e) g k).map Nine.residual=pencil e ∧
    Nine.residual (sheet (block e) g k).det=X^Fintype.card J ∧
    Ideal.span (Artin.maximal l)=Ideal.span {(X:PS)^Fintype.card J}

theorem present (ha : 0 < a) (hn : 8≤n) (h : Drops m D v I F n)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8)
    (he : Test (pencil e)) : Presentation m D s v I F a b n e := by
  refine ⟨⟨leaf_equiv ha hn h⟩,?_⟩
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (one_ne_zero : (1:ZMod 2)≠0)
  let μ : ZMod 2 →+ Dual.Circle := χ
  have hμ : Function.Injective μ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rcases (show ∀ y : ZMod 2, y=0 ∨ y=1 by decide) x with hz|hz
    · exact hz
    subst x
    exact (hχ hx).elim
  obtain ⟨l,hl⟩ := coordinate_exists (s:=s) (a:=a) (b:=b) hn h e μ
  have hv := coordinates_see hn h e μ l hl hμ
  let f (i : J) : Dual.Char (Cell m D s v I F a b n) :=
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
  choose g k hg using fun i => Dual.relation T l hv killed t_zero (f i) (hz i)
  have hp : (sheet (block e) g k).map Nine.residual=pencil e := reduce_sheet _ _ _
  refine ⟨l,g,k,⟨probes_injective T l hv killed t_zero,
    Dual.span T l hv killed t_zero,?_⟩,hp,?_,fitting l ha hn h e μ hl hμ he⟩
  · intro i x
    rw [←hg,hf]
    abel
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hp,exact_order]

end Algebra

variable {k d r : ℕ} {m ε : ℚ} {S : Finset ℕ} {χ : Quad ℚ}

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
def Towers (K : IntermediateField ℚ AA) (M : ℕ) (m : ℚ)
    (r : ℕ) (S : Finset ℕ) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (ψ : K.fixingSubgroup →* Digit (height r)) : Prop :=
  let u := qθ ρ θ r
  let v := ψ.comp ρ
  let I := outside ρ r S
  ∀ F : K →+* ℚ_[2], ∃ d' : ℕ, d' ≤ M ∧
    ∃ e : (Fin d' → ZMod 2) ≃ₗ[ZMod 2] Jet (m:K) (-1) (pattern (project v)) I F 8,
      Test (pencil e) ∧
      ∀ a b n : ℕ, 0 < a → 8 ≤ n → ∀ (ht : a+(b+1)≤height r) (hu : a+(n+1)≤height r),
        Nonempty (Leaf (m:K) (-1) u v I F a b n ≃+
          Relative.H (orbit (m:=(m:K)) (D:= -1) u v ht hu) (plain ρ r S) F) ∧
        Presentation (m:K) (-1) (project u) (project v) I F a b n e ∧
        (∀ j:ℕ, 8*(a+b) ≤ j+1 → j≤n →
          rows (m:K) (-1) (project u) (project v) I F a b n=
          rows (m:K) (-1) (project u) (project v) I F a b j)

set_option maxHeartbeats 1000000 in
theorem lift (s : Sample k ε m) (he : Intertwines i ρ) (hc : Continuous ρ)
    (hρ : Function.Bijective ρ) (hS : ∀ p∈S, p.Prime ∧ ¬p∣2)
    (hB : divisors (bad m) ⊆ S) (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ)
    (hθ : Visible K.fixingSubgroup S θ) (hψ : Signed r z ψ)
    (ht : StrictControl m ρ r S (ψ.comp ρ))
    (hr : Realized K M m r S ρ ψ) : Towers K M m r S ρ θ ψ := by
  intro F
  obtain ⟨d',hd',e,_,_,h₀,_⟩ := hr (-1) (by simp) F
  refine ⟨d',hd',e,h₀,?_⟩
  intro a b n ha hn ht' hu
  have h : Drops (m:K) (-1) (project (ψ.comp ρ)) (outside ρ r S) F n :=
    fun j hj _ => (ht (-1) (by simp) F n (room hu)).2 j hj
  exact ⟨⟨cohomology s he hc hρ hS hB hδ hb hθ hψ ht' hu⟩,
    present ha hn h e h₀,fun _ hj hk => stable hn h hj hk⟩

end Mover

def Family (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  Nonempty (K →+* ℚ_[2]) ∧
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto (fun i => height (p i)) atTop atTop ∧ Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ - 1).det ≠ 0 ∧
    ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ

set_option maxHeartbeats 1500000 in
theorem stage (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Family s hχ B := by
  have hS' : ∀ p ∈ S ∪ divisors (bad m), p.Prime ∧ ¬p∣2 :=
    fun p hp => (Finset.mem_union.mp hp).elim (hS p) (divisors_spec p)
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := models s T hS'
  refine ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,?_⟩
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
  have hB : ∀ p∈B, p.Prime ∧ ¬p∣2 :=
    fun p hp => (Finset.mem_union.mp hp).elim (hS' p) (divisors_spec p)
  have hbad : divisors (bad m) ⊆ B :=
    fun _ hh => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hh)))
  obtain ⟨θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hp,hn,ha,hg,hJ,hdet,hstage⟩ := hf
  have hz : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) :=
    (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hz).symm
  refine ⟨(ReciprocalSums.Arithmetic.Scalar.cut_localization hd.out hc.2.1 h7 hχ).2.2.2.1,
    θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,
    tame_height (fun i => (ha i).1) hn,hp,hn,ha,hg,hJ,hdet,?_⟩
  filter_upwards [hstage] with j hj
  obtain ⟨hr,f,x,z,ψ,hx,het,hψ,hmax,hpair,hctl,hrl⟩ := hj
  exact ⟨hr,f,x,z,ψ,hx,het,hψ,hmax,hpair,hctl,
    lift s he hρ hbij hB hbad hz heq hθ hψ hctl hrl⟩

end ReciprocalSums.DescentCohomology.Stage
end

/-!
# One moving-prime limit of the strict integral dual relations

Start with any cofinal ultrafilter fixed in advance. At i use the
2^a-torsion and the t^(a+1), u^(16a+1) quotient where
a=floor((height(rᵢ)-1)/17). The tame exponent has room, and the u-height
is already in the stable range. In particular an entire square relation,
all its entries and its determinant use one filter and one collection of
actual H¹ groups. This does not simply assign a matrix to an abstract
dimension. No comparison with a prescribed H² determinant is inferred.
-/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open scoped Classical Topology PowerSeries.WithPiTopology

def cutSize (r : ℕ) : ℕ := (height r - 1) / 17

theorem cutSize_grows {p : ℕ → ℕ} (hp : Tendsto (fun i => height (p i)) atTop atTop) :
    Tendsto (fun i => cutSize (p i)) atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hp.eventually (eventually_ge_atTop (17*n+1))] with i hi
  change 17*n+1 ≤ height (p i) at hi
  unfold cutSize
  omega

variable {K : IntermediateField ℚ AA} {m : ℚ} {S : Finset ℕ}
    {ρ : Γ K →* K.fixingSubgroup}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {d M r : ℕ} {ψ : K.fixingSubgroup →* Digit (height r)}

/-- The matrix must literally arise from the integral relations on
characters of the normalized relative cohomology group at this prime. -/
def AtMatrix (K : IntermediateField ℚ AA) (m : ℚ) (r : ℕ) (S : Finset ℕ)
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
      (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] Jet (m:K) (-1) (pattern (project v)) I F 8)
      (l : Fin d → Dual.Char (Leaf (m:K) (-1) u v I F a a n))
      (g k : Fin d → Fin d × Fin (a+1) → ℕ),
    Nonempty (Leaf (m:K) (-1) u v I F a a n ≃+
      Relative.H (orbit (m:=(m:K)) (D:= -1) u v ht hu) (plain ρ r S) F) ∧
    Resolves (block e) g k l ∧ B=sheet (block e) g k ∧ B.map Nine.residual=pencil e ∧
    Ideal.span (Artin.maximal l)=Ideal.span {(X:PS)^d} ∧
    R={ Y : Mat d | ∀ i, IntegralRow l (Y i) } ∧
    rows (m:K) (-1) (project u) (project v) I F a a n=
      rows (m:K) (-1) (project u) (project v) I F a a (n-1)

theorem Towers.matrix (ht : Towers K M m r S ρ θ ψ) (hr : 0<cutSize r)
    (F : K →+* ℚ_[2]) :
    ∃ d ≤ M, ∃ (B : Mat d) (R : Set (Mat d)),
      AtMatrix K m r S ρ θ ψ F d B R ∧ Valid R B ∧ Nine.residual B.det=X^d := by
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

variable {k : ℕ} {ε : ℚ} {χ : Quad ℚ}

/-- All coefficients of the same integer matrices converge along V.
The tame determinant remains distinguished modulo (2,t). -/
def Motion (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  Nonempty (K →+* ℚ_[2]) ∧
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto (fun i => height (p i)) atTop atTop ∧ Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ - 1).det ≠ 0 ∧
    Tendsto (fun i => cutSize (p i)) atTop atTop ∧
    ∀ (F : K →+* ℚ_[2]) (V : Ultrafilter ℕ), (V : Filter ℕ)≤atTop →
    ∃ j ≤ 18*Nat.card (Tag K (allowance d S)), ∃ (B : ℕ → Mat j) (L : Mat j) (R : ℕ → Set (Mat j)),
      (∀ᶠ i in V, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ ∧
      AtMatrix K m (p i) S ρ θ ψ F j (B i) (R i)) ∧
      Tendsto B V (𝓝 L) ∧ (∀ a b n, ∀ᶠ i in V, Fold a b n (B i) L) ∧
      Tendsto (fun i => (B i).det) V (𝓝 L.det) ∧ Nine.residual L.det=X^j ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 ∧
      Ideal.span (Limit.limits V R)=Ideal.span {(X:PS)^j}

set_option maxHeartbeats 1500000 in
theorem Family.motion (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ)
    (hf : Stage.Family s hχ S) : Motion s hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  obtain ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hp,hn,ha,hg,hJ,
    hdet,hstage⟩ := hf
  have hprec := cutSize_grows hdeg
  refine ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hp,hn,ha,hg,hJ,
    hdet,hprec,?_⟩
  intro F V hV
  let P := fun (j i : ℕ) (B : Mat j) (R : Set (Mat j)) => ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Towers K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ θ ψ ∧
      AtMatrix K m (p i) S ρ θ ψ F j B R
  apply Limit.realize_all V P
  apply Filter.Eventually.filter_mono hV
  filter_upwards [hstage,hprec.eventually (eventually_ge_atTop 1)] with i hi hpi
  obtain ⟨hp',f,x,z,ψ,hx,het,hψ,hmax,hpair,hctl,ht⟩ := hi
  obtain ⟨d',hd',B,R,hB,hrR,hδ'⟩ := Towers.matrix ht hpi F
  exact ⟨d',hd',B,R,⟨hp',f,x,z,ψ,hx,het,hψ,hmax,hpair,hctl,ht,hB⟩,hrR,hδ'⟩

set_option maxHeartbeats 1500000 in
theorem moving (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Motion s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := stage s T hS
  exact ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,Family.motion s hχ hf⟩

end ReciprocalSums.DescentCohomology.Stage
end
