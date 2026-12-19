import ReciprocalSums.LevelStructures.CrossKSign
import ReciprocalSums.ResidualRepresentations.Strict
import ReciprocalSums.SimultaneousPrimes.CrossRadicals

/-! The actual split two-torsion is rational. A single scalar detection
estimate therefore works in each coordinate, with the same prescribed
cochain and without introducing an auxiliary quadratic character. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Residual
open ReciprocalSums.Selmer (Γ Ω ι resGal emb_zero)
open ReciprocalSums.ResidualRepresentations (Strict parity parity_mul parity_trivial)
open ReciprocalSums.TameSymbols PowerSeries Filter ReciprocalSums.EllipticCurves.Tower
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K}
def fiber (m D : K) : AddSubgroup (Geom m D) where
  carrier := {P | P+P=0}
  zero_mem' := zero_add _
  add_mem' := by
    intro P Q hP hQ
    change (P+Q)+(P+Q)=0
    rw [add_add_add_comm,show P+P=0 from hP,show Q+Q=0 from hQ,zero_add]
  neg_mem' := by
    intro P hP
    change -P + -P=0
    rw [←neg_add_rev,show P+P=0 from hP,neg_zero]

def move (σ : Γ K) : fiber m D →+ fiber m D where
  toFun P := ⟨G5.CTSk.actHom (stable m D) σ P.val,by
    change G5.CTSk.actHom (stable m D) σ P.val+G5.CTSk.actHom (stable m D) σ P.val=0
    rw [←map_add,show P.val+P.val=0 from P.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero (G5.CTSk.actHom (stable m D) σ))
  map_add' P Q := Subtype.ext (map_add (G5.CTSk.actHom (stable m D) σ) P.val Q.val)

section Split
variable [CharZero K] (hm : m≠0) (hl : m≠D) (hd : D≠0)

include hm hl hd in
theorem move_fixed (σ : Γ K) (P : fiber m D) : move σ P=P :=
  Subtype.ext (geom_fixed_of_two hm hd hl P.val P.property σ)

private theorem pair_exists (P : fiber m D) :
    ∃ z : ℤˣ × ℤˣ, geomTor hm hd hl z.1 z.2=P.val := by
  obtain ⟨u,v,he⟩ := torsion_surjective (emb_zero hm) (emb_zero hd)
    ((ι K).injective.ne hl) P.val P.property
  exact ⟨(u,v),he⟩

private def printPair (P : fiber m D) : ℤˣ × ℤˣ :=
  Classical.choose (pair_exists hm hl hd P)

private theorem print_spec (P : fiber m D) :
    geomTor hm hd hl (printPair hm hl hd P).1 (printPair hm hl hd P).2=P.val :=
  Classical.choose_spec (pair_exists hm hl hd P)

private theorem pair_unique (P : fiber m D) {u v : ℤˣ} (h : geomTor hm hd hl u v=P.val) :
    (printPair hm hl hd P).1=u ∧ (printPair hm hl hd P).2=v :=
  torsion_injective (emb_zero hm) (emb_zero hd) ((ι K).injective.ne hl)
    ((print_spec hm hl hd P).trans h.symm)

def frame : fiber m D →+ ZMod 2 × ZMod 2 where
  toFun P := (parity (printPair hm hl hd P).1,parity (printPair hm hl hd P).2)
  map_zero' := by
    obtain ⟨h₁,h₂⟩ := pair_unique hm hl hd 0 (u:=1) (v:=1)
      (tor11 (emb_zero hm) (emb_zero hd) ((ι K).injective.ne hl))
    rw [h₁,h₂]
    decide
  map_add' P Q := by
    have hs : geomTor hm hd hl ((printPair hm hl hd P).1*(printPair hm hl hd Q).1)
        ((printPair hm hl hd P).2*(printPair hm hl hd Q).2)=(P+Q).val := by
      exact (torsion_mul (emb_zero hm) (emb_zero hd) ((ι K).injective.ne hl) _ _ _ _).trans
        (congrArg₂ (·+·) (print_spec hm hl hd P) (print_spec hm hl hd Q))
    obtain ⟨h₁,h₂⟩ := pair_unique hm hl hd _ hs
    rw [h₁,h₂,parity_mul,parity_mul]; rfl

theorem frame_injective : Function.Injective (frame hm hl hd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  have he : parity (printPair hm hl hd P).1=0 := congrArg Prod.fst h
  have hf : parity (printPair hm hl hd P).2=0 := congrArg Prod.snd h
  apply Subtype.ext
  change P.val=0
  rw [←print_spec hm hl hd P,(parity_trivial _).mp he,(parity_trivial _).mp hf]
  exact tor11 _ _ _

include hm hl hd in
theorem eq_all {x y : fiber m D} (h : ∀ f : fiber m D →+ ZMod 2, f x=f y) : x=y := by
  apply frame_injective hm hl hd
  exact Prod.ext (h ((AddMonoidHom.fst _ _).comp (frame hm hl hd)))
    (h ((AddMonoidHom.snd _ _).comp (frame hm hl hd)))

end Split

abbrev Vector (m D : K) := ℕ → fiber m D

def turn (P : Γ K → PS) (σ : Γ K) (v : Vector m D) : Vector m D :=
  fun j => ∑ i ∈ Finset.range (j+1), (coeff i (P σ)).val • move σ (v (j-i))

def line (f : fiber m D →+ ZMod 2) (v : Vector m D) : PS :=
  PowerSeries.mk (fun i => f (v i))

theorem coeff_line (f : fiber m D →+ ZMod 2) (v : Vector m D) (i : ℕ) :
    coeff i (line f v)=f (v i) := by rw [line,coeff_mk]

theorem line_turn (P : Γ K → PS) (σ : Γ K) (f : fiber m D →+ ZMod 2)
    (v : Vector m D) :
    line f (turn P σ v)=P σ*line (f.comp (move σ)) v := by
  apply PowerSeries.ext
  intro j
  rw [coeff_line,turn,map_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coeff i (P σ)*coeff k (line (f.comp (move σ)) v))]
  apply Finset.sum_congr rfl
  intro ij _
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,coeff_line,AddMonoidHom.comp_apply]

variable {n j : ℕ} {P : Γ K → PS} {c : Γ K → Vector m D}
def Cocycle (n : ℕ) (P : Γ K → PS) (c : Γ K → Vector m D) : Prop :=
  ∀ i ≤ n, Loc (fun σ => c σ i) ∧
    ∀ σ τ, c (σ*τ) i=c σ i+turn P σ (c τ) i

def boundary (P : Γ K → PS) (v : Vector m D) (σ : Γ K) (i : ℕ) : fiber m D :=
  turn P σ v i-v i

theorem Cocycle.line_data (hc : Cocycle n P c) (f : fiber m D →+ ZMod 2)
    (i : ℕ) (hi : i ≤ n) :
    Loc (fun σ => coeff i (line f (c σ))) ∧
    ∀ σ τ, coeff i (line f (c (σ*τ)))=coeff i (line f (c σ)+line f (turn P σ (c τ))) := by
  constructor
  · intro σ
    filter_upwards [(hc _ hi).1 σ] with τ h
    rw [coeff_line,coeff_line,h]
  intro σ τ
  rw [coeff_line,(hc _ hi).2,map_add,map_add,coeff_line,coeff_line]

theorem line_boundary (f : fiber m D →+ ZMod 2) (v : Vector m D) (σ : Γ K) (i : ℕ) :
    f (boundary P v σ i)=coeff i (line f (turn P σ v)-line f v) := by
  rw [boundary,map_sub,map_sub,coeff_line,coeff_line]

variable [CharZero K] {F : K →+* ℚ_[2]} {I : Set (Γ K)}

theorem geometric (hm : m≠0) (hl : m≠D) (hd : D≠0)
    (hs : Strict P F I j) (hc : Cocycle (j+8) P c)
    (hu : ∀ τ ∈ I, ∀ i ≤ j+7, c τ i=0) (v : Vector m D)
    (hw : ∀ σ, ∀ i ≤ j+5, c (resGal F σ) i=boundary P v (resGal F σ) i) :
    ∀ σ, ∀ i ≤ j, c σ i=boundary P v σ i := by
  intro σ i hi
  apply eq_all hm hl hd
  intro f
  have line_fixed (τ : Γ K) (x : Vector m D) : line f (turn P τ x)=P τ*line f x := by
    rw [line_turn]
    have hh : f.comp (move τ)=f := by
      apply AddMonoidHom.ext
      intro y
      rw [AddMonoidHom.comp_apply,move_fixed hm hl hd]
    rw [hh]
  have hC : CocTo (j+4) P (fun τ => line f (c τ)) := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := hc.line_data f k (by omega)
    refine ⟨h₁,fun a b => ?_⟩
    rw [h₂,line_fixed]
  have hB (τ : Γ K) (k : ℕ) :
      f (boundary P v τ k)=coeff k ((P τ-1)*line f v) := by
    rw [line_boundary,line_fixed,sub_mul,one_mul]
  rw [hB,←coeff_line]
  refine hs _ _ hC ?_ ?_ σ i hi
  · intro τ hτ k hk
    rw [coeff_line,hu τ hτ k (by omega),map_zero]
  intro τ k hk
  rw [coeff_line,hw τ k (by omega),hB]

end ReciprocalSums.CrossPrime.Triad.Residual
