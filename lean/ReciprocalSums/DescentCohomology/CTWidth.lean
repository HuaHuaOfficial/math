import ReciprocalSums.DescentCohomology.CTCycle
import ReciprocalSums.DescentCohomology.CTStage
/-!
# Transfer of the labelled presentation at precision three

An arbitrary candidate two-term model only needs to be compared at
the single Artin quotient F₂[[t]]/(t³). Rectangular changes of coordinates
are allowed; summands with a unit differential need not be counted.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Compare
open Matrix PowerSeries ReciprocalSums.TameSymbols ReciprocalSums.DescentCohomology.Cycle
open scoped Classical

variable {J R V : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]

def zeroAt {J : Type} (n : ℕ) (x : J → PS) : Prop := ∀ i, X^n ∣ x i

def nullAt (n : ℕ) (A : Matrix J J PS) (x : J → PS) : Prop :=
  zeroAt n (A *ᵥ x)

omit [Fintype J] [DecidableEq J] in
theorem lower {x : J → PS} {n k : ℕ} (hk : k≤n) (h : zeroAt n x) :
    zeroAt k x := fun i => (pow_dvd_pow _ hk).trans (h i)

omit [DecidableEq J] [Fintype R] [DecidableEq R] in
theorem pass_zero {x : J → PS} {n : ℕ} (h : zeroAt n x) (B : Matrix R J PS) :
    zeroAt n (B *ᵥ x) := by
  intro i
  apply Finset.dvd_sum
  exact fun j _ => dvd_mul_of_dvd_right (h j) _

omit [Fintype J] [DecidableEq J] in
theorem factor_x {x : J → PS} {n : ℕ} (h : zeroAt n x) :
    ∃ y, x=(X:PS)^n • y := by
  choose y hy using h
  exact ⟨y,funext hy⟩

omit [Fintype J] [DecidableEq J] in
theorem strip {x : J → PS} {a b : ℕ} (h : zeroAt (a+b) ((X:PS)^a • x)) :
    zeroAt b x := by
  intro j
  obtain ⟨w,hw⟩ := h j
  rw [Pi.smul_apply,smul_eq_mul,pow_add,mul_assoc] at hw
  exact ⟨w,mul_left_cancel₀ (pow_ne_zero a X_ne_zero) hw⟩

def drops (A : Matrix J J PS) : Prop :=
  ∀ x, nullAt 3 A x → zeroAt 1 x

omit [DecidableEq J] in
theorem higher {A B : Matrix J J PS} (ha : drops A) (hm : ∀ x, nullAt 3 A x → nullAt 3 B x)
    (k : ℕ) (x : J → PS) (h : nullAt (k+3) A x) : nullAt (k+3) B x := by
  induction k generalizing x with
  | zero => exact hm x h
  | succ k ih =>
    obtain ⟨y,rfl⟩ := factor_x (ha x (lower (show 3≤k+1+3 by omega) h))
    unfold nullAt at h ih ⊢
    rw [mulVec_smul,show k+1+3=1+(k+3) by omega] at h ⊢
    have hb := ih y (strip h)
    intro j
    rw [pow_add,Pi.smul_apply,smul_eq_mul]
    exact mul_dvd_mul_left _ (hb j)

theorem congruent {A B : Matrix J J PS} (hb : drops B)
    (he : ∀ x, nullAt 3 A x ↔ nullAt 3 B x) :
    Ideal.span {A.det}=Ideal.span {B.det} := by
  have ha : drops A := fun x hx => hb x ((he x).mp hx)
  have aux (U W : Matrix J J PS) (hu : drops U) (h : ∀ x, nullAt 3 U x → nullAt 3 W x) :
      Ideal.span {W.det} ≤ Ideal.span {U.det} := by
    have ht : Nine.Test U := by
      intro x hx j
      simpa only [pow_one] using hu x (lower (show 3≤9 by decide) hx) j
    obtain ⟨Z,rfl⟩ := ht.factor W (higher hu h 6)
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton,det_mul]
    exact dvd_mul_left _ _
  exact le_antisymm (aux B A hb (fun x => (he x).mpr)) (aux A B ha (fun x => (he x).mp))

section TrueModel
variable (p : J → J) (hp : Function.Involutive p)
include hp

theorem extract_vec {x : J → PS} (h : nullAt 3 (pencil p) x) :
    ∃ y : J → PS, x=(X:PS) • (pencil p *ᵥ y) := by
  obtain ⟨y,hy⟩ := factor_x h
  refine ⟨y,funext fun j => mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=ZMod 2))) ?_⟩
  have h' := congrArg (fun u => pencil p *ᵥ u) hy
  change pencil p *ᵥ (pencil p *ᵥ x)=pencil p *ᵥ ((X:PS)^3 • y) at h'
  rw [mulVec_mulVec,square p hp,smul_mulVec,one_mulVec,mulVec_smul,
    show (X:PS)^3=X^2*X from pow_succ _ _,mul_smul] at h'
  exact congrFun h' j

theorem precision (x : J → PS) :
    nullAt 3 (pencil p) x ↔ ∃ v, zeroAt 3 (x - measured p 1 v) := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := extract_vec p hp h
    let v := fun i => coeff 0 (y i) + (coeff 1 (y i)+coeff 1 (y (p i)))
    refine ⟨v,?_⟩
    rw [measured,pow_one,←smul_sub]
    intro j
    rw [Pi.smul_apply,smul_eq_mul,pow_succ']
    apply mul_dvd_mul_left
    rw [Pi.sub_apply,line,line,X_pow_dvd_iff]
    intro n hn
    have hn' : n=0 ∨ n=1 := by omega
    rcases hn' with rfl|rfl
    · rw [map_sub,sub_eq_zero]
      simp only [coeff_zero_eq_constantCoeff,map_add,map_mul,constantCoeff_X,constantCoeff_C,
        zero_mul,add_zero,v,hp j]
      exact (by decide : ∀ a b c d : ZMod 2, a+b=a+(c+d)+(b+(d+c))) _ _ _ _
    rw [map_sub,sub_eq_zero]
    simp [v,coeff_succ_X_mul]
    exact add_comm _ _
  rintro ⟨v,hv⟩
  have hh := pass_zero hv (pencil p)
  rw [mulVec_sub] at hh
  have hm : zeroAt 3 (pencil p *ᵥ measured p 1 v) := by
    rw [measured,mulVec_smul,mulVec_mulVec,square p hp,smul_mulVec,
      one_mulVec,smul_smul,←pow_add]
    exact fun _ => dvd_mul_right _ _
  exact fun j => by simpa only [Pi.sub_apply,sub_add_cancel] using dvd_add (hh j) (hm j)

end TrueModel

/-- The graph of the coordinate comparison on the one Artin quotient.
The rectangular maps are used only up to t³ on vectors that occur. -/
def Match (A : Matrix R R PS) (read : V → J → PS) : Prop :=
  ∃ (f : Matrix J R PS) (g : Matrix R J PS), ∀ x y,
    (nullAt 3 A x ∧ zeroAt 3 (y-f *ᵥ x)) ↔
    (zeroAt 3 (x-g *ᵥ y) ∧ ∃ v, zeroAt 3 (y-read v))

theorem kernel {p : J → J} (hp : Function.Involutive p)
    {read : V → J → PS} {e : V ≃ (J → ZMod 2)}
    (he : ∀ y, read y=measured p 1 (e y)) (y : J → PS) :
    nullAt 3 (pencil p) y ↔ ∃ v, zeroAt 3 (y-read v) := by
  rw [precision p hp]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := e.surjective x
    exact ⟨v,by rw [he];exact hx⟩
  rintro ⟨v,hv⟩
  rw [he] at hv
  exact ⟨e v,hv⟩

theorem matched {p : J → J} (hp : Function.Involutive p)
    {read : V → J → PS} {e : V ≃ (J → ZMod 2)}
    (he : ∀ y, read y=measured p 1 (e y)) : Match (pencil p) read := by
  refine ⟨1,1,fun x y => ?_⟩
  have aux {x y : J → PS} (hx : nullAt 3 (pencil p) x) (h : zeroAt 3 (y-x)) :
      zeroAt 3 (x-y) ∧ nullAt 3 (pencil p) y := by
    have hz := pass_zero h (pencil p)
    rw [mulVec_sub] at hz
    refine ⟨fun j => ?_,fun j => ?_⟩
    · rw [←neg_sub,Pi.neg_apply]
      exact dvd_neg.mpr (h j)
    simpa only [Pi.sub_apply,sub_add_cancel] using dvd_add (hz j) (hx j)
  rw [one_mulVec,one_mulVec,←kernel hp he]
  exact ⟨fun h => aux h.1 h.2, fun h => (aux h.2 h.1).symm⟩

omit [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] in
theorem glue {x : R → PS} {y : J → PS} (n : ℕ) :
    zeroAt n (Sum.elim x y) ↔ zeroAt n x ∧ zeroAt n y := by
  refine ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,?_⟩
  rintro ⟨a,b⟩ (i|j)
  · exact a i
  exact b j

omit [DecidableEq R] in
theorem top (A : Matrix R R PS) (f : Matrix J R PS) (u : R ⊕ J → PS) :
    nullAt 3 (fromBlocks A 0 (-f) (1:Matrix J J PS)) u ↔
      nullAt 3 A (u ∘ Sum.inl) ∧ zeroAt 3 ((u ∘ Sum.inr)-f *ᵥ (u ∘ Sum.inl)) := by
  rw [nullAt,fromBlocks_mulVec,zero_mulVec,add_zero,neg_mulVec,one_mulVec,
    add_comm (-(f *ᵥ _)),←sub_eq_add_neg,glue,nullAt]

omit [DecidableEq J] in
theorem bottom (B : Matrix J J PS) (g : Matrix R J PS) (u : R ⊕ J → PS) :
    nullAt 3 (fromBlocks (1:Matrix R R PS) (-g) 0 B) u ↔
      zeroAt 3 ((u ∘ Sum.inl)-g *ᵥ (u ∘ Sum.inr)) ∧ nullAt 3 B (u ∘ Sum.inr) := by
  rw [nullAt,fromBlocks_mulVec,zero_mulVec,zero_add,neg_mulVec,one_mulVec,
    ←sub_eq_add_neg,glue,nullAt]

theorem shrink {p : J → J} (hp : Function.Involutive p) (g : Matrix R J PS) :
    drops (fromBlocks (1 : Matrix R R PS) (-g) 0 (pencil p)) := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := (bottom _ _ u).mp hu
  obtain ⟨y,hy⟩ := extract_vec p hp h₂
  have hz : zeroAt 1 (u ∘ Sum.inr) := by
    rw [hy]
    intro j
    rw [pow_one]
    exact dvd_mul_right _ _
  have hx : zeroAt 1 (u ∘ Sum.inl) := by
    intro j
    simpa only [Pi.sub_apply,sub_add_cancel] using
      dvd_add (lower (show 1≤3 by decide) h₁ j) (pass_zero hz g j)
  rintro (i|j)
  · exact hx i
  exact hz j

theorem exact_det {p : J → J} (hp : Function.Involutive p)
    {read : V → J → PS} {e : V ≃ (J → ZMod 2)}
    (he : ∀ y, read y=measured p 1 (e y)) (A : Matrix R R PS) (h : Match A read) :
    Ideal.span {A.det}=Ideal.span {(X:PS)^Fintype.card J} := by
  obtain ⟨f,g,hfg⟩ := h
  have hm (u : R ⊕ J → PS) :
      nullAt 3 (fromBlocks A 0 (-f) (1:Matrix J J PS)) u ↔
      nullAt 3 (fromBlocks (1:Matrix R R PS) (-g) 0 (pencil p)) u := by
    rw [top,bottom,kernel hp he]
    exact hfg _ _
  have hh := congruent (shrink hp g) hm
  rw [det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,mul_one,
    one_mul,Cycle.order p hp] at hh
  exact hh

end ReciprocalSums.DescentCohomology.Compare
end


/-!
# Both residual axes over a single actual sample

The anticyclotomic label acts on E[2], geometrically split; the tame
edge recorded earlier acts on the isogenous J.  We record their two
presentations over exactly the same field and global group.  This is
not a comparison of the two integral complexes.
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
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Decomposition ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology PowerSeries.WithPiTopology

variable {k d N : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}

def Anchored (m : ℚ) (S : Finset ℕ) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic) : Prop :=
  ∃ (hm : (m:K)≠0) (hl : (m:K)≠1) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (L : IntermediateField ℚ AA) (_ : NumberField L) (z : Γ K),
    Cut ρ (bit ρ θ) L ∧ bit ρ θ z=1 ∧
    ∀ (N : ℕ) (_ : N≠0) (_ : divisors N⊆S) (F : K →+* ℚ_[2]),
      ∃ (_ : Fintype (OddPlaces L N)) (Q : OddPlaces L N → Ideal ZI)
        (g : OddPlaces L N → Γ K) (u : OddPlaces L N → OddPlaces L N),
        Tests ρ (bit ρ θ) N F Q g ∧ Deck z ρ (bit ρ θ) N F Q g u ∧
        (∃ x : Old N → K.fixingSubgroup, ∀ q, AbsoluteFrob q.val (x q).val) ∧
        ∀ (x : Old N → K.fixingSubgroup) (_ : ∀ q, AbsoluteFrob q.val (x q).val),
          let n₀ := 4*∑ q, 2^(θ (x q)).toAdd.valuation
          (Cycle.pencil (Cycle.sheet u)).det=(X:PS)^n₀ ∧
          ∀ (n k : ℕ) (_ : 2≤n) (hk : k+1<2^n),
            let read := Cycle.readings hm hl hρ hθ hk F g
            (∃ e : Cycle.Actual hm hl hρ hθ hk F N ≃ (Cycle.Axis L N → ZMod 2),
              ∀ y, read y=Cycle.measured (Cycle.sheet u) k (e y)) ∧
            Ideal.span (Cycle.relations k read)=Ideal.span {(X:PS)^n₀} ∧
            (k=1 → Compare.Match (Cycle.pencil (Cycle.sheet u)) read ∧
              ∀ (a : ℕ) (A : Matrix (Fin a) (Fin a) PS), Compare.Match A read →
                Ideal.span {A.det}=Ideal.span {(X:PS)^n₀})

set_option maxHeartbeats 1600000 in
theorem anchor (s : Sample k ε m) (hp : d.Prime) (hm : d%16=7)
    (hp7 : 7<d) (hχ : Cuts (-(d:ℚ)) χ)
    {θ : (cutField χ).fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible (cutField χ).fixingSubgroup S θ) : Anchored m S ρ θ := by
  let K := cutField χ
  let := cut_number_field hχ
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact ReciprocalSums.EllipticCurves.Center.cut_open χ
  have hKN : K.fixingSubgroup.Normal := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    unfold cutGroup
    infer_instance
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  have hm' : (m:K)≠0 := by exact_mod_cast s.gates.1.ne'
  have hl : (m:K)≠1 := by exact_mod_cast s.gates.2.1.ne
  obtain ⟨L,hL,hc,hcard⟩ := cut_census hp hm hp7 hχ ho he hρ (first_bit hρ hθ)
    (first_nonzero he.bijective hθ) (first_unram hθ)
  obtain ⟨_,_,_,_,hf⟩ := ReciprocalSums.Arithmetic.Scalar.cut_localization hp hm hp7 hχ
  obtain ⟨z,hz⟩ := first_nonzero he.bijective hθ
  refine ⟨hm',hl,hρ,hθ,L,hL,z,hc,hz,fun N hN hs F => ?_⟩
  have hb : Separated ρ F := fun _ => base_zero ho he hρ (hf F).1
  obtain ⟨hfin,hsize⟩ := hcard N hN F
  obtain ⟨Q,g,h⟩ := tests he hc hb (first_bit hρ hθ) hz (first_unram hθ) hN hsize
  obtain ⟨u,hu⟩ := h.deck hz (first_unram hθ) hN
  let : Finite (OddPlaces L N) := finite_places hN
  let hu' := Cycle.sheet_sq hu.1
  let := Fintype.ofFinite (OddPlaces L N)
  refine ⟨inferInstance,Q,g,u,h,hu,?_,?_⟩
  · choose x hx _hx' using fun q : Old N => (hθ.2.2.2.2.2 q.val (hs q.prop)).2.2
    exact ⟨x,hx⟩
  intro x hx
  have hval : Fintype.card (Cycle.Axis L N) = 4*∑ q, 2^(θ (x q)).toAdd.valuation := by
    change Fintype.card (Bool × OddPlaces L N) = _
    rw [Fintype.card_prod,Fintype.card_bool,←Nat.card_eq_fintype_card,
      Decomposition.count he hc hθ hK hN hs x hx]
    ring
  refine ⟨(Cycle.order _ hu').trans (congrArg (fun n => (X:PS)^n) hval),?_⟩
  intro n j hn hj
  obtain ⟨e,hr⟩ := Cycle.actual hm' hl hρ hθ hj he hn hN hs hb h hu
  refine ⟨⟨e,hr⟩,?_,?_⟩
  · rw [Cycle.fitting _ hu' j _ e hr,hval]
  intro heq
  subst j
  refine ⟨Compare.matched hu' hr, fun a A hA => ?_⟩
  rw [Compare.exact_det hu' hr A hA,hval]

/-- The same global group supports both computations. -/
def Joined (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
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
    Anchored m S ρ θ ∧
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


set_option maxHeartbeats 1700000 in
theorem arithmetic (s : Sample k ε m) (T : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    let B := (S ∪ divisors (bad m)) ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Joined s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := moving s T hS
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨hF,θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hdeg,hp,hn,ha,hg,hJ,
    hdet,hprec,hstage⟩ := hf
  exact ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hF,θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,
    hdeg,hp,hn,ha,hg,hJ,hdet,hprec,anchor s hd.out hc.2.1 h7 hχ he hρ hθ,hstage⟩

end ReciprocalSums.DescentCohomology.Stage
end
