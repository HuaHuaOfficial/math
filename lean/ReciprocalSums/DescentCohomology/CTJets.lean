import ReciprocalSums.DescentCohomology.CTFinite

/-!
# The finite strict jet space on actual residual two-torsion

An element has zero dyadic trivialization. Tails are zeroed, not counted.
A strict character probe tests the first nonvanishing coefficient:
first its invariant quotient and then its submodule coordinate. No
bound on the number of maps from an infinite group to a finite set
is used.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.Selmer (Γ resGal Ω Cuts ι cuts_exists Quad)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.RayClassGroups ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {n : ℕ}

/-- The strict cocycles with dyadic trivialization already subtracted. -/
def jets (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :
    AddSubgroup (Γ K → ReciprocalSums.ResidualRepresentations.Vector m D) where
  carrier := {c | (c,0)∈cycles m D P I F n ∧ ∀ σ i, n < i → c σ i=0}
  zero_mem' := ⟨(cycles m D P I F n).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hut⟩ ⟨hv,hvt⟩
    have h := (cycles m D P I F n).add_mem hu hv
    refine ⟨?_,fun σ i hi => ?_⟩
    · change (u+v,(0 : ReciprocalSums.ResidualRepresentations.Vector m D)+0) ∈ cycles m D P I F n at h
      rw [add_zero] at h
      exact h
    change u σ i + v σ i=0
    rw [hut _ _ hi,hvt _ _ hi,zero_add]
  neg_mem' := by
    intro v hv
    rw [show -v=v from funext fun _ => funext fun _ => vector_self _]
    exact hv

abbrev Jet (m D : K) (P : Γ K → PS) (I : Set (Γ K)) (F : K →+* ℚ_[2]) (n : ℕ) :=
  ↥(jets m D P I F n)

theorem mem_jets {x : Γ K → ReciprocalSums.ResidualRepresentations.Vector m D} :
    x∈jets m D P I F n ↔ Cocycle n P x ∧
      (∀ τ∈I, ∀ l ≤ n, x τ l=0) ∧ (∀ σ, ∀ l ≤ n, x (resGal F σ) l=0) ∧
      ∀ σ i, n < i → x σ i=0 := by
  change ((Cocycle n P x ∧ _ ∧
    ∀ σ, ∀ i ≤ n, x (resGal F σ) i=boundary P 0 (resGal F σ) i) ∧ _) ↔ _
  simp only [boundary,turn_zero,Pi.zero_apply,sub_zero,and_assoc]

theorem first_turn (hp : ∀ σ, coeff 0 (P σ)=1) (σ : Γ K)
    (x : ReciprocalSums.ResidualRepresentations.Vector m D) (j : ℕ) (hz : ∀ i < j, x i=0) :
    turn P σ x j=move σ (x j) := by
  rw [turn,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [hp,Nat.sub_zero,ZMod.val_one,one_smul]
  intro i hi₀ hi
  have him := Finset.mem_range.mp hi₀
  rw [hz (j-i) (by omega),map_zero,smul_zero]

variable {J : Type} {a : J → Γ K}

theorem Detect.both [CharZero K] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠1) (hd : D≠0) (y : Γ K → fiber m D)
    (hc : Loc y) (hσ : ∀ σ τ, y (σ*τ) = y σ + move σ (y τ))
    (hu : ∀ τ∈I, y τ=0) (hf : ∀ σ, y (resGal F σ)=0)
    (hz : ∀ i, y (a i)=0) :
    ∀ σ, y σ=0 := by
  obtain ⟨κ,hκ⟩ := cuts_exists hm
  let u := hκ.choose
  have hr : u^2=ι K m := hκ.choose_spec.2.1
  let b := frame hm hl hd hr
  have e (σ τ) : b (y (σ*τ)) = b (y σ) +
      ((b (y τ)).1+bits κ σ*(b (y τ)).2,(b (y τ)).2) := by
    rw [hσ,map_add,show b = frame hm hl hd hr from rfl,frame_move hm hl hd hr hκ]
  have aux (f : ZMod 2 × ZMod 2 → ZMod 2) (hf0 : f 0=0)
      (he : ∀ σ τ, f (b (y (σ*τ)))=f (b (y σ))+f (b (y τ))) :
      ∀ σ, f (b (y σ))=0 := by
    refine ha (fun σ => f (b (y σ))) ⟨⟨?_,fun σ _ τ _ => he σ τ⟩,?_,?_⟩ ?_
    · intro σ
      filter_upwards [hc σ] with τ hτ
      rw [hτ]
    · intro τ hτ
      simp only [hu τ hτ,map_zero,hf0]
    · intro σ
      simp only [hf,map_zero,hf0]
    intro i
    simp only [hz,map_zero,hf0]
  have h₂ : ∀ σ, (b (y σ)).2=0 := aux Prod.snd rfl (by
    intro σ τ
    rw [e]
    rfl)
  have h₁ : ∀ σ, (b (y σ)).1=0 := aux Prod.fst rfl (by
    intro σ τ
    rw [e,h₂,mul_zero,add_zero]
    rfl)
  intro σ
  apply frame_injective hm hl hd hr
  rw [map_zero]
  exact Prod.ext (h₁ σ) (h₂ σ)

theorem Detect.inject [CharZero K] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠1) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Function.Injective (fun c : Jet m D P I F n =>
      fun j : J => fun i : Fin (n+1) => c.val (a j) i) := by
  intro x y h
  let c := x-y
  obtain ⟨hc,hu,hf,ht⟩ := mem_jets.mp c.property
  have hv (i : ℕ) : ∀ σ, c.val σ i=0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i≤n
      · refine ha.both hm hl hd (fun σ => c.val σ i) (hc i hi).1 ?_
          (fun τ hτ => hu τ hτ i hi) (fun σ => hf σ i hi) ?_
        · intro σ τ
          change c.val (σ*τ) i=c.val σ i + move σ (c.val τ i)
          rw [(hc i hi).2,first_turn hp σ (c.val τ) i (fun j hj => ih j hj τ)]
        intro j
        change x.val (a j) i - y.val (a j) i=0
        exact sub_eq_zero.mpr (congrFun (congrFun h j) ⟨i,Nat.lt_succ_of_le hi⟩)
      exact fun σ => ht σ i (by omega)
  exact sub_eq_zero.mp (Subtype.ext (funext (fun σ => funext (fun i => hv i σ))))

theorem Detect.finite [CharZero K] [Finite J] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠1) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Finite (Jet m D P I F n) := by
  obtain ⟨κ,hκ⟩ := cuts_exists hm
  have : Finite (fiber m D) := Finite.of_injective _ (frame_injective hm hl hd hκ.choose_spec.2.1)
  exact Finite.of_injective _ (ha.inject hm hl hd hp n)

/-- The normalized class is not an enlargement or merely a dimension
estimate. Here is the comparison with the original two-slot quotient. -/
def toCycle : Jet m D P I F n →+ cycles m D P I F n where
  toFun c := ⟨(c.val,0),c.property.1⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add _).symm)

def toH : Jet m D P I F n →+ StrictH1 m D P I F n :=
  (QuotientAddGroup.mk' ((boundaries m D P n).addSubgroupOf (cycles m D P I F n))).comp toCycle

theorem norm_injective : Function.Injective (toH (m:=m) (D:=D) (P:=P) (I:=I) (F:=F) (n:=n)) := by
  intro c d he
  have hz : toH (c-d)=(0 : StrictH1 m D P I F n) := by rw [map_sub,he,sub_self]
  change QuotientAddGroup.mk (toCycle (c-d))=(0 : StrictH1 m D P I F n) at hz
  rw [QuotientAddGroup.eq_zero_iff] at hz
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤n
  · have hb : (c-d).val σ i=boundary P 0 σ i := hz σ i hi
    rw [boundary,turn_zero,Pi.zero_apply,sub_zero] at hb
    exact hb
  exact (c-d).property.2 σ i (by omega)

theorem norm_surjective (hb : boundaries m D P n ≤ cycles m D P I F n) :
    Function.Surjective (toH (m:=m) (D:=D) (P:=P) (I:=I) (F:=F) (n:=n)) := by
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro x
  let z := x.val - (boundary P x.val.2,x.val.2)
  have hz : z∈cycles m D P I F n :=
    (cycles m D P I F n).sub_mem x.property (hb (show
      (boundary P x.val.2,x.val.2)∈boundaries m D P n from fun _ _ _ => rfl))
  have hz0 : z.2=0 := sub_self _
  let c := fun σ j => if j≤n then z.1 σ j else 0
  have hc (σ) (j : ℕ) (hj : j≤n) : c σ j=z.1 σ j := ite_eq_left hj
  have hc' : c∈jets m D P I F n := by
    refine mem_jets.mpr ⟨fun j hj => ⟨?_,?_⟩,?_,?_,fun _ _ hj => ite_eq_right (not_le.mpr hj)⟩
    · intro σ
      filter_upwards [(hz.1 j hj).1 σ] with τ hτ
      exact (hc τ j hj).trans (hτ.trans (hc σ j hj).symm)
    · intro σ τ
      change c (σ*τ) j=c σ j + turn P σ (c τ) j
      rw [hc _ j hj,hc _ j hj,turn_agree P σ (hc τ) j hj]
      exact (hz.1 j hj).2 σ τ
    · exact fun τ hτ j hj => (hc τ j hj).trans (hz.2.1 τ hτ j hj)
    intro σ j hj
    change c (resGal F σ) j=0
    rw [hc _ j hj,hz.2.2 σ j hj,hz0,boundary,turn_zero,Pi.zero_apply,sub_zero]
  let d : Jet m D P I F n := ⟨c,hc'⟩
  refine ⟨d,Eq.symm (sub_eq_zero.mp ?_)⟩
  change QuotientAddGroup.mk x - QuotientAddGroup.mk (toCycle d)=(0 : StrictH1 m D P I F n)
  rw [←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  intro σ j hj
  change x.val.1 σ j - c σ j=boundary P (x.val.2-0) σ j
  rw [sub_zero,hc _ j hj]
  change x.val.1 σ j - (x.val.1 σ j - boundary P x.val.2 σ j)=_
  exact sub_sub_cancel _ _

def normalization (hb : boundaries m D P n ≤ cycles m D P I F n) :
    Jet m D P I F n ≃+ StrictH1 m D P I F n :=
  AddEquiv.ofBijective toH ⟨norm_injective,norm_surjective hb⟩

end ReciprocalSums.DescentCohomology.Wires
