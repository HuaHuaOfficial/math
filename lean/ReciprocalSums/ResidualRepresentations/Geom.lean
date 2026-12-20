import ReciprocalSums.ResidualRepresentations.Series
import ReciprocalSums.ResidualRepresentations.Match

/-!
# Matching a dyadic boundary by a global geometric boundary

Both the cocycle identity and the boundary are computed in actual
geometric two-torsion. No split residual representation is required.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {n j : ℕ} {P : Γ K → PS}
    {c : Γ K → Vector m D}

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

variable [CharZero K] {κ : Quad K} {F : K →+* ℚ_[2]} {I : Set (Γ K)}

set_option maxHeartbeats 800000 in
theorem geometric (hm : m≠0) (hl : m≠1) (hd : D≠0) (hκ : Cuts m κ)
    (hp : ActTo (j+4) P) (hi : ∀ τ ∈ I, bits κ τ=0)
    (hs : Strict P F I j) (hs' : Strict P F I (j+4))
    (hc : Cocycle (j+8) P c)
    (hu : ∀ τ ∈ I, ∀ i ≤ j+7, c τ i=0)
    (v : Vector m D)
    (hw : ∀ σ, ∀ i ≤ j+5, c (resGal F σ) i=boundary P v (resGal F σ) i) :
    ∀ σ, ∀ i ≤ j, c σ i=boundary P v σ i := by
  let r := hκ.choose
  have hr : r^2=ι K m := hκ.choose_spec.2.1
  let f := low hm hl hd hr
  let g := high hm hl hd hr
  have hf (σ : Γ K) (v : Vector m D) :
      line f (turn P σ v)=P σ*(line f v+C (bits κ σ)*line g v) :=
    low_turn hm hl hd hr hκ P σ v
  have hg (σ : Γ K) (v : Vector m D) :
      line g (turn P σ v)=P σ*line g v :=
    high_turn hm hl hd hr hκ P σ v
  have ha : Upper (j+4) P (bits κ) (fun σ => line f (c σ)) (fun σ => line g (c σ)) := by
    intro i h
    obtain ⟨h₁,h₂⟩ := hc.line_data f i (by omega)
    refine ⟨h₁,?_⟩
    intro σ τ
    rw [h₂,hf]
  have hb : CocTo (j+8) P (fun σ => line g (c σ)) := by
    intro i h
    obtain ⟨h₁,h₂⟩ := hc.line_data g i h
    refine ⟨h₁,?_⟩
    intro σ τ
    rw [h₂,hg]

  have hI (τ : Γ K) (ht : τ∈I) (i : ℕ) (h : i≤j+7) :
      coeff i (line f (c τ))=0 ∧ coeff i (line g (c τ))=0 := by
    rw [coeff_line,coeff_line,hu τ ht i h,map_zero,map_zero]; exact ⟨rfl,rfl⟩
  have hw' (σ : Γ ℚ_[2]) (i : ℕ) (h : i≤j+5) :
      let τ := resGal F σ
      coeff i (line f (c τ))=coeff i (P τ*(line f v+C (bits κ τ)*line g v)-line f v) ∧
      coeff i (line g (c τ))=coeff i ((P τ-1)*line g v) := by
    dsimp only
    rw [coeff_line,coeff_line,hw σ i h,line_boundary,line_boundary,hf,hg,sub_mul,one_mul]
    exact ⟨rfl,rfl⟩
  have hv := two_lines hp (bits_char κ) hi hs hs' ha hb hI (line f v) (line g v) hw'
  intro σ i hi'
  obtain ⟨h₁,h₂⟩ := hv σ i hi'
  apply frame_injective hm hl hd hr
  apply Prod.ext
  · change f (c σ i)=f (boundary P v σ i)
    rw [line_boundary,hf,←coeff_line]
    exact h₁
  change g (c σ i)=g (boundary P v σ i)
  rw [line_boundary,hg,←coeff_line]
  rwa [sub_mul,one_mul] at h₂

end ReciprocalSums.ResidualRepresentations
