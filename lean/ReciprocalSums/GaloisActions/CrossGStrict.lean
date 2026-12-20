import ReciprocalSums.GaloisActions.CrossGTwo

/-! Actual strict classes on the two-torsion of the given roots.  The
same eight-degree budget as in the comparison theorem is kept, although
only one application of scalar detection is now needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Residual
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations (Strict outside)
open ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS} {n j : ℕ}
    {F : K →+* ℚ_[2]} {I : Set (Γ K)}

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

def trimCycles (h : j≤n) :
    cycles m D P I F n →+ cycles m D P I F j where
  toFun x := ⟨x.val,fun i hi => x.property.1 i (hi.trans h),
    fun τ hτ i hi => x.property.2.1 τ hτ i (hi.trans h),
    fun σ i hi => x.property.2.2 σ i (hi.trans h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def trim (h : j≤n) :
    StrictH1 m D P I F n →+ StrictH1 m D P I F j :=
  QuotientAddGroup.map _ _ (trimCycles h) (by
    intro x hx
    change ∀ σ, ∀ i ≤ n, x.val.1 σ i=boundary P x.val.2 σ i at hx
    exact fun σ i hi => hx σ i (hi.trans h))

theorem trim_trans {l : ℕ} (h : j≤n) (g : l≤j) (x : StrictH1 m D P I F n) :
    trim g (trim h x)=trim (g.trans h) x :=
  QuotientAddGroup.induction_on x (fun _ => rfl)

section

theorem move_mul (σ τ : Γ K) :
    move (m:=m) (D:=D) (σ*τ)=(move σ).comp (move τ) := by
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext (G5.CTSk.act_mul (h:=stable m D) σ τ x.val)

variable [CharZero K] (hm : m≠0) (hl : m≠D) (hd : D≠0)
include hm hl hd
theorem move_loc (u : fiber m D) : Loc (fun σ : Γ K => move σ u) := by
  intro σ
  exact Eventually.of_forall fun τ => (move_fixed hm hl hd τ u).trans (move_fixed hm hl hd σ u).symm

theorem turn_loc (hp : ActTo n P) (v : Vector m D) (i : ℕ) (hi : i≤n) :
    Loc (fun σ => turn P σ v i) := by
  intro σ
  have hc : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, coeff j.val (P τ)=coeff j.val (P σ) :=
    fun j => (hp.2 j.val (by omega)).1 σ
  have hm : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, move τ (v (i-j.val))=move σ (v (i-j.val)) :=
    fun _ => move_loc hm hl hd _ _
  filter_upwards [eventually_all.mpr hc,eventually_all.mpr hm] with τ hτ hτ'
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg₂ (fun a : ZMod 2 => fun x : fiber m D => a.val • x)
    (hτ ⟨j,Finset.mem_range.mp hj⟩) (hτ' ⟨j,Finset.mem_range.mp hj⟩)

theorem turn_mul (hp : ActTo n P) (σ τ : Γ K) (v : Vector m D) (i : ℕ) (hi : i≤n) :
    turn P (σ*τ) v i=turn P σ (turn P τ v) i := by
  apply eq_all hm hl hd
  intro f
  rw [←coeff_line f (turn P (σ*τ) v),←coeff_line f (turn P σ (turn P τ v)),
    line_turn,line_turn,line_turn,←mul_assoc,move_mul]
  have hh : ∀ l ≤ i, coeff l (P (σ*τ))=coeff l (P σ*P τ) :=
    fun l h => (hp.2 l (h.trans hi)).2 σ τ
  exact coeff_right hh _

theorem turn_fixed {σ : Γ K} (h : P σ=1) (k : ∀ x : fiber m D, move σ x=x)
    (v : Vector m D) : turn P σ v=v := by
  funext i
  apply eq_all hm hl hd
  intro f
  rw [←coeff_line f (turn P σ v),line_turn,h,one_mul,coeff_line,AddMonoidHom.comp_apply,k]

end

theorem turn_sub (P : Γ K → PS) (σ : Γ K) (v w : Vector m D) (i : ℕ) :
    turn P σ (v-w) i=turn P σ v i-turn P σ w i := by
  have hn : -w=w := funext fun _ => vector_self _
  rw [sub_eq_add_neg,hn,turn_add,sub_eq_add_neg,vector_self]

theorem diagonal [CharZero K] (hm : m≠0) (hl : m≠D) (hd : D≠0) (hp : ActTo n P)
    (hi : ∀ τ ∈ I, ∀ v : Vector m D, turn P τ v=v) (b : Vector m D) :
    (boundary P b,b)∈cycles m D P I F n := by
  refine ⟨fun i h => ⟨?_,?_⟩,?_,fun _ _ _ => rfl⟩
  · intro σ
    filter_upwards [turn_loc hm hl hd hp b i h σ] with τ ht
    exact congrArg (·-b i) ht
  · intro σ τ
    change turn P (σ*τ) b i-b i=turn P σ b i-b i+turn P σ (turn P τ b-b) i
    rw [turn_sub,turn_mul hm hl hd hp σ τ b i h]
    abel
  intro τ hτ i _
  change turn P τ b i-b i=0
  rw [hi τ hτ,sub_self]

theorem turn_agree (P : Γ K → PS) (σ : Γ K) {v w : Vector m D}
    (h : ∀ i ≤ n, v i=w i) (j : ℕ) (hj : j≤n) : turn P σ v j=turn P σ w j := by
  apply Finset.sum_congr rfl
  intro k _
  rw [h (j-k) (by omega)]

theorem all_boundaries [CharZero K] (hm : m≠0) (hl : m≠D) (hd : D≠0) (hp : ActTo n P)
    (hi : ∀ τ ∈ I, ∀ v : Vector m D, turn P τ v=v) :
    boundaries m D P n ≤ cycles m D P I F n := by
  intro x hx
  obtain ⟨hc,hu,_⟩ := diagonal (F:=F) hm hl hd hp hi x.2
  change ∀ σ, ∀ i ≤ n, x.1 σ i=boundary P x.2 σ i at hx
  refine ⟨fun i h => ⟨?_,?_⟩,?_,fun σ => hx _⟩
  · intro σ
    filter_upwards [(hc i h).1 σ] with τ ht
    exact (hx τ i h).trans (ht.trans (hx σ i h).symm)
  · intro σ τ
    rw [hx (σ*τ) i h,hx σ i h,turn_agree _ _ (hx τ) i h]
    exact (hc i h).2 σ τ
  intro τ hτ i h
  exact (hx τ i h).trans (hu τ hτ i h)

section Family
open Ideal NumberField ReciprocalSums.QuadraticOrders ReciprocalSums.Primary
open ReciprocalSums.EllipticCurves.Center (cutField)
variable {L : IntermediateField ℚ AA} {u v : ℚ} {r d : ℕ}
    {ρ : Γ L →* L.fixingSubgroup} {S : Finset ℕ}
    {a : L.fixingSubgroup} {ψ : L.fixingSubgroup →* Digit n} {ξ : Γ L →* Digit n}
    {χ : Quad ℚ}

def Detects (m D : ℚ) (ρ : Γ L →* L.fixingSubgroup) (r : ℕ) (S : Finset ℕ)
    (ξ : Γ L →* Digit n) : Prop :=
  let P := series ξ
  ∀ (F : L →+* ℚ_[2]) (j : ℕ), j+8<2^n →
    ∀ (c : Γ L → Vector (m:L) (D:L)) (b : Vector (m:L) (D:L)), Cocycle (j+8) P c →
    (∀ τ ∈ outside ρ r S, ∀ a ≤ j+7, c τ a=0) →
    (∀ σ, ∀ a ≤ j+5, c (resGal F σ) a=boundary P b (resGal F σ) a) →
    ∀ σ, ∀ a ≤ j, c σ a=boundary P b σ a

theorem radical_slots (s : RadicalFrame u v) (K : Type) [Field K] [CharZero K] :
    (u:K)≠0 ∧ (u:K)≠(v:K) ∧ (v:K)≠0 := by
  exact ⟨by exact_mod_cast (s.pos.trans s.lt).ne',by exact_mod_cast s.lt.ne',by exact_mod_cast s.pos.ne'⟩

theorem detects_of_scalar (s : RadicalFrame u v)
    (ha : ∀ (F : L →+* ℚ_[2]) (j : ℕ), j+4<2^n → Strict (series ξ) F (outside ρ r S) j) :
    Detects u v ρ r S ξ := by
  obtain ⟨hm,hl,hd⟩ := radical_slots s L
  intro F j hj c b hZ hu hw
  exact geometric hm hl hd (ha F j (by omega)) hZ hu b hw

theorem Detects.zero (h : Detects u v ρ r S ξ)
    (w : L →+* ℚ_[2]) (hj : j+8<2^n) :
    trim (m:=(u:L)) (D:=(v:L)) (P:=series ξ) (I:=outside ρ r S) (F:=w)
      (show j≤j+8 by omega) = 0 := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro y
  change QuotientAddGroup.mk (trimCycles (show j≤j+8 by omega) y) = (0 :
    StrictH1 (u:L) (v:L) (series ξ) (outside ρ r S) w j)
  rw [QuotientAddGroup.eq_zero_iff]
  exact h w j hj y.val.1 y.val.2 y.property.1
    (fun τ hτ i hi => y.property.2.1 τ hτ i (by omega))
    (fun σ i hi => y.property.2.2 σ i (by omega))

def StrictControl (u v : ℚ) (ρ : Γ L →* L.fixingSubgroup) (r : ℕ) (S : Finset ℕ)
    (ξ : Γ L →* Digit n) : Prop :=
  let P := series ξ
  let I := outside ρ r S
  ∀ (F : L →+* ℚ_[2]) (i : ℕ), i<2^n →
    boundaries (u:L) (v:L) P i ≤ cycles (u:L) (v:L) P I F i ∧
    ∀ (j : ℕ) (h : j+8 ≤ i),
      trim (m:=(u:L)) (D:=(v:L)) (P:=P) (I:=I) (F:=F) (show j ≤ i by omega)=0

theorem Detects.control (h : Detects u v ρ r S (ψ.comp ρ))
    (s : RadicalFrame u v) (hc : Continuous ρ) (hψ : Signed r a ψ) :
    StrictControl u v ρ r S (ψ.comp ρ) := by
  intro F i hi
  obtain ⟨hm,hl,hd⟩ := radical_slots s L
  have hx : Continuous (ψ.comp ρ) := hψ.1.comp hc
  refine ⟨all_boundaries hm hl hd (action_to hx hi) ?_,?_⟩
  · intro τ ht b
    have hP : (ψ.comp ρ) τ=1 := by
      apply hψ.2.2.1
      obtain ⟨Q,hQ,hn,hq⟩ := ht.1
      exact ⟨Q,hQ,fun hh => hn (Q.mul_mem_left _ hh),hq⟩
    exact turn_fixed hm hl hd (series_one hP) (move_fixed hm hl hd τ) b
  intro j hj
  apply AddMonoidHom.ext
  intro x
  rw [←trim_trans hj (show j≤j+8 by omega),h.zero F (hj.trans_lt hi)]
  rfl

def StrictFamily (m D : ℚ) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
    Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    ∀ (δ ω α₀ : A), δ^2= -(d:A) → 2*ω=1+δ →
    ∀ (r : ℕ) [Fact r.Prime] (g : GI) (f : A →+* ZMod r) (x : A),
      PrimeAt (algebraMap A ZI) δ α₀ h S g f x →
      ∃ (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height r)),
        ExactTame K.fixingSubgroup r a ∧ Signed r a ψ ∧ Largest r ψ ∧
        ScalarBound f (ψ.comp ρ) ∧
        (∀ θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic, Visible K.fixingSubgroup S θ →
          Function.Surjective (fun σ => (θ σ,ψ σ))) ∧
        Detects m D ρ r S (ψ.comp ρ) ∧ StrictControl m D ρ r S (ψ.comp ρ)

theorem strict_family (s : RadicalFrame u v) {hχ : Cuts (-(d:ℚ)) χ}
    (h : Saturated hχ S) : StrictFamily u v hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨u₀,ρ,he,hρ,hb,hf⟩ := h
  refine ⟨u₀,ρ,he,hρ,hb,?_⟩
  intro δ ω α hδ hω r hr g f x hp
  obtain ⟨a,ψ,ha,hψ,hM,hB,hθ,hP⟩ := hf δ ω α hδ hω r g f x hp
  have hD : Detects u v ρ r S (ψ.comp ρ) := by
    apply detects_of_scalar s
    intro F j hj c w hc hu hw σ l hl'
    have hv := hP F j hj c w hc (fun τ h₁ h₂ => hu τ ⟨h₁,h₂⟩) hw σ
    have hh := X_pow_dvd_iff.mp hv l (by omega)
    rwa [map_sub,sub_eq_zero] at hh
  exact ⟨a,ψ,ha,hψ,hM,hB,hθ,hD,hD.control s hρ hψ⟩
end Family

end ReciprocalSums.CrossPrime.Triad.Residual
