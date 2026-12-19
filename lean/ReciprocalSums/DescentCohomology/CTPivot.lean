import ReciprocalSums.DescentCohomology.CTBridge
import ReciprocalSums.TateModule.TateIsogeny

/-!
# One supported determinant with two arithmetic edge certificates

J is the direct sum of actual inertia readings over the first
anticyclotomic layer of the old support, and two Tate readings at
each of the two new absolute probes. No presentation or choice of
global bases of relations occurs as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ReciprocalSums.DescentCohomology.Glue
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Wing PowerSeries Matrix ReciprocalSums.TameSymbols
open scoped Classical

variable {M I : Type} [AddCommGroup M] [Fintype I] [DecidableEq I]
    (D : Datum M) (H : I → Dual.Char M)

def pivot (e : I → I) : Matrix I I Sheet :=
  Matrix.of (fun i j => (if i=j then 1 else 0) -
    (if e i=j then 1 else 0) + X*(if i=j then 1 else 0))

theorem row_select (x : M) (i : I) :
    Wing.row D H (fun j => if i=j then 1 else 0) x=H i x := by
  change (∑ j, paired D (H j) x (if i=j then 1 else 0))=_
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
    simpa only [Nat.cast_one,one_smul] using paired_nat D (H i) x 1
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj),map_zero]
  simp

theorem row_pivot (x : M) (e : I → I) (i : I)
    (he : H (e i) x=H i x+H i (D.T x)) :
    Wing.row D H (pivot e i) x=0 := by
  have hv : ∀ j, (∑ k, paired D (H k) x (if j=k then 1 else 0))=H j x :=
    row_select D H x
  have ht : ∀ j, (∑ k, paired D (H k) (D.T x) (if j=k then 1 else 0))=H j (D.T x) :=
    row_select D H (D.T x)
  simp only [Wing.row,pivot,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.of_apply,map_add,
    map_sub,paired_step,Finset.sum_add_distrib,Finset.sum_sub_distrib,hv,ht,he]
  abel

def under : PowerSeries ℤ_[2] →+* PS := PowerSeries.map (PadicInt.toZMod (p:=2))

theorem old_digit (e : I → I) (he : Function.Involutive e) (G : Matrix I I Sheet) :
    under (edge (pivot e-2*G).det)=(X:PS)^Fintype.card I := by
  let h := under.comp edge
  have hx : h X=X := by simp [h,under,edge]
  have hv : (pivot e-2*G).map h=Cycle.pencil e := by
    rw [two_mul]
    ext i j : 1
    have hn (x : PS) : -x=x := neg_eq_of_add_eq_zero_left (Cycle.twice x)
    simp only [pivot,Matrix.map_apply,Matrix.add_apply,Matrix.of_apply,
      map_add,map_mul,Cycle.pencil,Cycle.deckMatrix,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hx,sub_eq_add_neg]
    split_ifs <;> simp [Cycle.twice]
    exact hn 1
  change h _=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hv,Cycle.order e he]

omit [DecidableEq I] in
theorem row_blocks {J : Type} [Fintype J] (L : J → Dual.Char M)
    (A : Matrix I I Sheet) (B : Matrix J J Sheet) (x : M)
    (hx : ∀ i, Wing.row D H (A i) x=0) (hy : ∀ j, Wing.row D L (B j) x=0) :
    ∀ i, Wing.row D (Sum.elim H L) (fromBlocks A 0 0 B i) x=0 := by
  have hz {V : Type} [Fintype V] (r : V → Dual.Char M) :
      Wing.row D r (fun _ => 0) x=0 := by
    simp only [Wing.row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_zero,Finset.sum_const_zero]
  rintro (i|j) <;> rw [row_split] <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply,hz,add_zero,hx,hy]

end ReciprocalSums.DescentCohomology.Glue


namespace ReciprocalSums.DescentCohomology.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower PowerSeries NumberField
open ReciprocalSums.DescentCohomology.First (away Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift ReciprocalSums.DescentCohomology.Glue
open scoped Classical

abbrev Added := Fin 2 ⊕ Fin 2
abbrev Channels (K₁ : IntermediateField ℚ AA) [NumberField K₁] (N : ℕ) :=
  Cycle.Axis K₁ N ⊕ Added

variable {K K₁ : IntermediateField ℚ AA} [NumberField K₁] {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {a b n k p d N : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    {Q : OddPlaces K₁ N → Ideal ZI} {g : OddPlaces K₁ N → Γ K}
    {e : OddPlaces K₁ N → OddPlaces K₁ N} {r : Γ K}
    {s v : Γ K → ℕ} {σ τ : Bool → Γ K}
    {A : Axes (Geom m)} {L : Fin 2 → Dual.Char (Geom m)}

def oldProbe (g : OddPlaces K₁ N → Γ K) (L : Fin 2 → Dual.Char (Geom m))
    (j : Cycle.Axis K₁ N) : Dual.Char (Strict m ρ s v I F a b n) :=
  eval (g j.2) (L (cond j.1 1 0))

def newProbe (τ : Bool → Γ K) (L : Fin 2 → Dual.Char (Geom m)) :
    Added → Dual.Char (Strict m ρ s v I F a b n) :=
  Sum.elim (fun j => eval (τ false) (L j)) (fun j => eval (τ true) (L j))

def head (A : Axes (Geom m)) (ρ : Γ K →* K.fixingSubgroup)
    (s : Γ K → ℕ) (p : ℕ) (σ : Γ K) : Matrix (Fin 2) (Fin 2) Sheet :=
  twistBlock (matrix A (ReciprocalSums.Shear.rho m) (ρ σ).val) (s σ) p

local notation "clock" => Artin.project (dir ρ θ d)
local notation "grid" => Strict m ρ clock v (away ρ (N*p)) F a (b+1) n
local notation "shift" => shifts m ρ clock v (away ρ (N*p)) F a (b+1) n

theorem old_read (hL : Transverse.Rule A a L)
    (x : Strict m ρ s v I F a b n) (hy : ∀ j, oldProbe g L j x=0)
    (j : OddPlaces K₁ N) : x.val (g j) 0 0=0 := by
  apply hL.detect (x.property.1 _ _ _)
  intro t
  fin_cases t
  · exact hy (false,j)
  exact hy (true,j)

theorem new_off (z : Sample k ε m) (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L)
    (x : grid) (hu : U x=0)
    (ht : ∀ j i, i≤b+1 → newProbe τ L j ((T^i) x)=0) :
    ∀ t∈away ρ N, x.val t=0 := by
  refine pair_zero z hθ ho hb h hL x hu ?_
  rintro (_|_) j i hi
  · exact ht (.inl j) i hi
  exact ht (.inr j) i hi

theorem observes (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F) (hw : Label.Tests ρ (bit ρ θ) N F Q g)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L) :
    Wing.Sees shift (Sum.elim (oldProbe g L) (newProbe τ L)) := by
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
    (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : Label.Deck r ρ (bit ρ θ) N F Q g e)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L)
    (i : Cycle.Axis K₁ N) (x : grid) (hu : U x=0) (hx : (2:ℕ) • x=0)
    (ht : ∀ j l, l≤b+1 → newProbe τ L j ((T^l) x)=0) :
    Wing.row shift (oldProbe g L) (pivot (Cycle.sheet e) i) x=0 := by
  refine row_pivot _ _ _ _ _ ?_
  have ho' := new_off z hθ ho hb h hL x hu ht
  have hq := pair_relation z he hc hθ hd hN hs hz hw hx hu ho' i.2
  change L (cond i.1 1 0) (x.val (g (e i.2)) 0 0)=L (cond i.1 1 0) (x.val (g i.2) 0 0)+
    L (cond i.1 1 0) ((T x).val (g i.2) 0 0)
  rw [hq,map_add,t_apply]

open IsLocalRing
theorem edge_nonzero {v : Sheet} {i : ℕ} (h : coeff i (Nine.residual v)=1) :
    PowerSeries.map (residue ℤ_[2]) (constantCoeff v)≠0 := by
  have hc : coeff i (PowerSeries.map (PadicInt.toZMod (p:=2)) (constantCoeff v))≠0 := by
    change coeff i (Nine.residual v)≠0
    rw [h]; exact one_ne_zero
  rw [coeff_map,ne_eq,←RingHom.mem_ker, PadicInt.ker_toZMod] at hc
  have hd : coeff i (PowerSeries.map (residue ℤ_[2]) (constantCoeff v)) ≠ 0 := by
    rwa [coeff_map,ne_eq,residue_eq_zero_iff]
  exact fun h => hd (by rw [h,map_zero])

set_option maxHeartbeats 1100000 in
theorem block_edge {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Matrix V V Sheet) (B : Matrix W W Sheet) :
    edge (Matrix.fromBlocks A 0 0 B).det=edge A.det*edge B.det := by
  rw [Matrix.det_fromBlocks_zero₂₁,map_mul]

theorem core_seal {A B : Type} (f : A → Sheet) (g : B → Sheet)
    (ok : B → Prop) (m n : ℕ) (b y₀ y₁ : PowerSeries ℤ_[2])
    (first : ∀ a, under (edge (f a))=X^m)
    (hb : b=y₀*y₁)
    (h : ∃ a r, ok r ∧ edge (g r)=edge (f a)*b ∧
      coeff n (Nine.residual (g r))=1) :
    ∃ (Y : PowerSeries ℤ_[2]) (r : B), ok r ∧ under Y=X^m ∧
      edge (g r)=Y*y₀*y₁ ∧ coeff n (Nine.residual (g r))=1 ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff (g r))≠0 := by
  obtain ⟨a,r,hR,hE,hC⟩ := h
  exact ⟨edge (f a),r,hR,first a,hE.trans
    ((congrArg (fun z => edge (f a)*z) hb).trans (mul_assoc _ _ _).symm),hC,edge_nonzero hC⟩

/-- Retain the actual lift of the old-column defect.  This invariant
contains the whole upper triangular factorization, and not just its
valuation.  The old and new factors can be read using old_digit and
block_edge, respectively. -/
def Stack {M W V : Type} [Fintype V] [DecidableEq V] [AddCommGroup M] [Fintype W] [DecidableEq W]
    (D : Wing.Datum M) (H : W → Dual.Char M) (P : V ⊕ V → Dual.Char M)
    (B : Bool → Matrix V V Sheet) : Prop :=
  let r := Fintype.card (W ⊕ (V ⊕ V))
  Wing.Sees D (Sum.elim H P) ∧
    ∃ e : W → W, Function.Involutive e ∧
      ∃ (G : Matrix W W Sheet) (R : Matrix (W ⊕ (V ⊕ V)) (W ⊕ (V ⊕ V)) Sheet),
        (∀ i x, Wing.row D (Sum.elim H P) (R i) x=0) ∧
        edge R.det=edge (pivot e-2*G).det*edge (Matrix.fromBlocks (B false) 0 0 (B true)).det ∧
        coeff (r+4*r) (Nine.residual R.det)=1

set_option maxHeartbeats 950000 in
theorem stack {M W V : Type} [Fintype V] [DecidableEq V] [AddCommGroup M] [Fintype W] [DecidableEq W]
    (D : Wing.Datum M) (H : W → Dual.Char M) (P : V ⊕ V → Dual.Char M)
    (B : Bool → Matrix V V Sheet)
    (e : W → W) (he : Function.Involutive e)
    (hv : Wing.Sees D (Sum.elim H P))
    (hk : ∀ x, (2:ℕ) • x=0 → D.T x=0 → (D.U^4) x=0)
    (ho : ∀ i x, D.U x=0 → (2:ℕ) • x=0 →
      (∀ j k, k≤D.b → P j ((D.T^k) x)=0) → Wing.row D H (pivot e i) x=0)
    (hn : ∀ j x, D.U x=0 → Wing.row D P
      (Matrix.fromBlocks (B false) 0 0 (B true) j) x=0) :
    Stack D H P B :=
  ⟨hv,e,he,corners D H P hv 4 hk (pivot e) (Matrix.fromBlocks (B false) 0 0 (B true)) ho hn⟩

variable [Fintype (OddPlaces K₁ N)] [DecidableEq (OddPlaces K₁ N)]

/-- All three letters in the relation module and both edges refer
to one and the same Galois samples. The tame edge retains its
*exact* first certificate digit, not just the existential statement
that the formal power series is nonzero. -/
def Hinged (m : ℚ) (A : Axes (Geom m)) (L : Fin 2 → Dual.Char (Geom m))
    (ρ : Γ K →* K.fixingSubgroup) (F : K →+* ℚ_[2]) (p a b n : ℕ)
    (s v : Γ K → ℕ) (σ τ : Bool → Γ K) (g : OddPlaces K₁ N → Γ K) : Prop :=
  let D := shifts m ρ s v (away ρ (N*p)) F a b n
  Stack (V:=Fin 2) D (oldProbe g L) (newProbe τ L) (fun t => head A ρ s p (σ t))

set_option maxHeartbeats 700000 in
theorem matching (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hd : 2≤d) (hN : N≠0)
    (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : Label.Tests ρ (bit ρ θ) N F Q g)
    (hw' : Label.Deck r ρ (bit ρ θ) N F Q g e)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L)
    (hk : ∀ x : grid, (2:ℕ) • x=0 → T x=0 → (U^4) x=0) :
    Hinged m A L ρ F p a (b+1) n clock v σ τ g := by
  let H : Cycle.Axis K₁ N → Dual.Char grid := oldProbe g L
  let P : Added → Dual.Char grid := newProbe τ L
  let B := fun t => head A ρ clock p (σ t)
  have hv : Wing.Sees shift (Sum.elim H P) :=
    observes z he hc hθ hd hN hs hz hw ho hb h hL
  have hh : ∀ j x, U x=0 → Wing.row shift P
      (Matrix.fromBlocks (B false) 0 0 (B true) j) x=0 := by
    intro j x hu
    apply row_blocks shift (fun t => eval (τ false) (L t))
      (fun t => eval (τ true) (L t)) (B false) (B true) x _ _ j
    · exact pair_rows z he hc hθ ho hb h hL x hu false
    exact pair_rows z he hc hθ ho hb h hL x hu true
  exact stack (V:=Fin 2) shift H P B (Cycle.sheet e) (Cycle.sheet_sq hw'.1) hv hk
    (old_row z he hc hθ hd hN hs hz hw' ho hb h hL) hh

open ReciprocalSums.Primary
variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {δ α x₀ : 𝓞 K} {γ : GI} {j l : ℕ}
    {w : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit l}
    [Fact p.Prime] {f : 𝓞 K →+* ZMod p}

set_option maxHeartbeats 900000 in
theorem arithmetic (z : Sample k ε m)
    (hψ : Signed p w ψ) (hop : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) (eN : N=∏ q ∈ S,q)
    (hp : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x₀)
    (hb : ScalarBound f (ψ.comp ρ)) (hj : j+4<2^l)
    (hd : 2≤d) (hN : N≠0) (hs : divisors N⊆S) (hz : Separated ρ F)
    (hw : Label.Tests ρ (bit ρ θ) N F Q g)
    (hw' : Label.Deck r ρ (bit ρ θ) N F Q g e)
    (ho : ¬p∣2) (hg : ¬p∣Geometry.bad m)
    (h : Pair p ρ σ τ) (hL : Transverse.Rule A a L) :
    Hinged m A L ρ F p a (b+1) (j+4) clock (Artin.project (ψ.comp ρ)) σ τ g :=
  matching z he hc hθ hd hN hs hz hw hw' ho hg h hL
    (tame_four z hψ hop he hc hθ hS eN hp hb hj)

end ReciprocalSums.DescentCohomology.Spread
end


/-!
# The integral Euler edge at the two actual Frobenius probes

First take the finite normalization of the same anticyclotomic
character at each precision. Its positive and negative exponents
need not be small as natural numbers; it is their dyadic images
that tend to zero. No cancellation of 2 in the integral model
or choice of a subsequence of primes occurs.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Turn
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves ReciprocalSums.Selmer
open PowerSeries ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Spread Filter
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Topology Classical
set_option maxHeartbeats 420000

abbrev Tape := PowerSeries ℤ_[2]

section Limits
variable {ι : Type} {V : Filter ι} {a : ι → ℕ}

theorem padic {f : ι → ℤ_[2]} {b : ℤ_[2]}
    (h : ∀ n, ∀ᶠ i in V, digits n (f i) = digits n b) :
    Tendsto f V (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [h n] with i hi
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,
    ←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hi

theorem prime (h : ∀ n, ∀ᶠ i in V, a i ≡ 1 [MOD (2^n)]) :
    Tendsto (fun i => (a i : ℤ_[2])) V (𝓝 1) := by
  apply padic
  intro n
  filter_upwards [h n] with i hi
  rw [map_natCast,map_one]
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi

def exponent (n : ℕ) (v : ReciprocalSums.OnePlace.Dyadic) : ℕ :=
  (shave n v).toAdd.val

theorem project (ha : Tendsto a V atTop) {v : ι → ReciprocalSums.OnePlace.Dyadic}
    (hv : Tendsto v V (𝓝 1)) :
    Tendsto (fun i => (exponent (a i) (v i) : ℤ_[2])) V (𝓝 0) := by
  apply padic
  intro n
  have hx : ∀ᶠ i in V, shave n (v i)=shave n 1 :=
    ((shave_cont n).tendsto 1 |>.comp hv).eventually
      ((isOpen_discrete {shave n 1}).mem_nhds (Set.mem_singleton _))
  filter_upwards [ha.eventually (eventually_ge_atTop n),hx] with i hi h
  have e : digits n (v i).toAdd=ReciprocalSums.TateModule.digits n 0 := congrArg Multiplicative.toAdd h
  rw [←e,map_natCast]
  change ((digits (a i) (v i).toAdd).val : ZMod (2^n))=_
  have cast : ZMod.cast (digits (a i) (v i).toAdd) = digits n (v i).toAdd :=
    PadicInt.cast_toZModPow n (a i) hi (v i).toAdd
  exact (ZMod.cast_eq_val _).symm.trans cast

theorem product_digit (n k : ℕ) :
    (n.choose (k+1) : ℤ_[2]) * ((k:ℤ_[2])+1) =
    (n:ℤ_[2]) * ((n-1).choose k : ℤ_[2]) := by
  have hx : n.choose (k+1)*(k+1) = n*(n-1).choose k := by
    cases n with
    | zero => simp
    | succ n => simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
        using (Nat.add_one_mul_choose_eq n k).symm
  exact_mod_cast hx

theorem binom (ha : Tendsto (fun i => (a i : ℤ_[2])) V (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => ((a i).choose (k+1) : ℤ_[2])) V (𝓝 0) := by
  have hk : (0:ℝ)<‖(k:ℤ_[2])+1‖ := norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero k)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha _ (mul_pos hε hk)] with i hi
  rw [dist_zero_right] at hi ⊢
  apply lt_of_mul_lt_mul_right _ hk.le
  rw [←norm_mul,product_digit,norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hi

theorem expansion (n k : ℕ) :
    coeff k ((1+X : Tape)^n)=(n.choose k : ℤ_[2]) := by
  have h : (1+X : Tape)^n=(((1:Polynomial ℤ_[2])+Polynomial.X)^n).toPowerSeries :=
    by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem power (ha : Tendsto (fun i => (a i : ℤ_[2])) V (𝓝 0)) :
    Tendsto (fun i => (1+X : Tape)^(a i)) V (𝓝 1) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  rintro (_|k)
  · simp only [coeff_zero_eq_constantCoeff,map_pow,PowerSeries.constantCoeff_X,map_add,
      map_one,add_zero,one_pow]
    exact tendsto_const_nhds
  have hz : coeff (k+1) (1 : Tape)=0 := by
    simp
  simp only [expansion,hz]
  exact binom ha k

end Limits

variable {k : ℕ} {m ε : ℚ}
theorem conjugate (s : Sample k ε m) (g u : GI) :
    (J_matrix s (u*g*u⁻¹)).det=(J_matrix s g).det ∧
    (J_matrix s (u*g*u⁻¹)).trace=(J_matrix s g).trace := by
  have hA : (J_matrix s u).det * (J_matrix s u⁻¹).det=1 := by
    rw [←Matrix.det_mul,←map_mul,mul_inv_cancel,map_one,Matrix.det_one]
  have h : J_matrix s u * J_matrix s g=J_matrix s (u*g*u⁻¹) * J_matrix s u := by
    rw [←map_mul,←map_mul,inv_mul_cancel_right]
  have hx := det_trace_of_intertwine h (left_ne_zero_of_mul_eq_one hA)
  exact ⟨hx.1.symm,hx.2.symm⟩

def turn (B : ReciprocalSums.TateModule.Mat) (a p : ℕ) : Tape :=
  PowerSeries.map constantCoeff (twistBlock B a p).det

theorem formula (B : ReciprocalSums.TateModule.Mat) (a p : ℕ) :
    turn B a p=C B.det*((1+X)^a)^2 - C B.trace*(1+X)^a*C (p:ℤ_[2]) + (C (p:ℤ_[2]))^2 := by
  norm_num [turn,twistBlock,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  ring

variable {ι : Type} {V : Filter ι} {p n : ι → ℕ}
   {v : ι → ReciprocalSums.OnePlace.Dyadic} {g : ι → GI} {τ : GI}

theorem value (s : Sample k ε m) (A : Axes (Geom m))
    (hp : ∀ l, ∀ᶠ i in V, p i ≡ 1 [MOD (2^l)]) (hn : Tendsto n V atTop)
    (hv : Tendsto v V (𝓝 1))
    (hg : Tendsto (fun i => J_matrix s (g i)) V (𝓝 (J_matrix s τ)))
    (ht : (J_matrix s τ).det=1) :
    Tendsto (fun i => turn (matrix A (ReciprocalSums.Shear.rho m) (g i))
      (exponent (n i) (v i)) (p i)) V (𝓝 (C (2-(J_matrix s τ).trace))) := by
  have hp' := (continuous_C.tendsto (1:ℤ_[2])).comp (prime hp)
  have hw := power (project hn hv)
  have hd := (continuous_C.comp continuous_id.matrix_det).tendsto (J_matrix s τ) |>.comp hg
  have hr := (continuous_C.comp continuous_id.matrix_trace).tendsto (J_matrix s τ) |>.comp hg
  have hm := ((hd.mul (hw.pow 2)).sub ((hr.mul hw).mul hp')).add (hp'.pow 2)
  have he (w : GI) := (isogeny_invariants s A w).1
  have ht' (w : GI) := (isogeny_invariants s A w).2
  simp only [formula,he,ht']
  simpa only [Function.comp_def,id_eq,ht,map_one,one_pow,mul_one,map_sub,map_ofNat,
    show (1:Tape)-C (J_matrix s τ).trace+1=
      2-C (J_matrix s τ).trace from by ring] using hm

theorem opposite (s : Sample k ε m) (A : Axes (Geom m)) (u : GI)
    (hp : ∀ l, ∀ᶠ i in V, p i ≡ 1 [MOD (2^l)]) (hn : Tendsto n V atTop)
    (hv : Tendsto v V (𝓝 1))
    (hg : Tendsto (fun i => J_matrix s (g i)) V (𝓝 (J_matrix s τ)))
    (ht : (J_matrix s τ).det=1) :
    Tendsto (fun i => turn (matrix A (ReciprocalSums.Shear.rho m) (u*g i*u⁻¹))
      (exponent (n i) ((v i)⁻¹)) (p i)) V (𝓝 (C (2-(J_matrix s τ).trace))) := by
  have hv' : Tendsto (fun i => (v i)⁻¹) V (𝓝 1) := by simpa only [inv_one] using hv.inv
  refine (value s A hp hn hv' hg ht).congr (fun i => ?_)
  obtain ⟨a,b⟩ := isogeny_invariants s A (g i)
  obtain ⟨c,d⟩ := isogeny_invariants s A (u*g i*u⁻¹)
  rw [formula,formula,a,b,c,d,(conjugate s (g i) u).1,(conjugate s (g i) u).2]

end ReciprocalSums.DescentCohomology.Turn
end
