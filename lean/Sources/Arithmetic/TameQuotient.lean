import AstraTameArtin

/-!
# Extracting the first coefficient after subtracting the divided character

Only coefficients through degree three of the cocycle and degree four
of the action are used. There is no division in unrestricted H¹.
-/
noncomputable section
namespace AstraTame
open AstraSelmer DotsCurve.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {P c : Γ K → PS}

def quotientBit (P c : Γ K → PS) (σ : Γ K) : ZMod 2 := coeff 1 (c σ)-coeff 2 (P σ)

theorem loc_sub {G : Type} [TopologicalSpace G] {u v : G → ZMod 2}
    (hu : Loc u) (hv : Loc v) : Loc (fun σ => u σ-v σ) := by
  intro σ
  filter_upwards [hu σ,hv σ] with τ ha hb
  rw [ha,hb]

theorem quotient_char (hp : ActTo 4 P) (hc : CocTo 3 P c)
    (he : ∀ σ, coeff 0 (c σ)=coeff 1 (P σ)) :
    CharOn ⊤ (quotientBit P c) := by
  refine ⟨loc_sub (hc 1 (by decide)).1 (hp.2 2 (by decide)).1,?_⟩
  intro σ _ τ _
  unfold quotientBit
  rw [(hc 1 (by decide)).2,(hp.2 2 (by decide)).2,map_add,mul1,mul2,
    hp.1,hp.1,one_mul,one_mul,mul_one,he]
  ring

theorem quotient_cup {L : Type} [Field L] (F : K →+* L)
    (hp : ActTo 4 P) (hc : CocTo 3 P c)
    (he : ∀ σ, coeff 0 (c σ)=coeff 1 (P σ))
    (h1 : ∀ σ, coeff 1 (P (resGal F σ))=0)
    {χ ψ : Quad L} (hχ : ∀ σ, coeff 2 (P (resGal F σ))=bits χ σ)
    (hψ : ∀ σ, quotientBit P c (resGal F σ)=bits ψ σ) : CupZero χ ψ := by
  have hl := loc_sub (hc 3 le_rfl).1 (hp.2 4 le_rfl).1
  refine ⟨_,hl.pre (f:=fun σ => resGal F σ) (resGal F).continuous,?_⟩
  intro σ _ τ _
  dsimp only
  rw [map_mul,(hc 3 le_rfl).2,(hp.2 4 le_rfl).2,map_add,mul3,mul4,
    hp.1,hp.1,he,h1,h1,←hχ,←hψ,quotientBit]
  simp only [one_mul,mul_one,zero_mul,mul_zero,add_zero]
  rw [←AstraHilbert.bit_neg (coeff 2 (P (resGal F σ)) *
    (coeff 1 (c (resGal F τ))-coeff 2 (P (resGal F τ))))]
  ring

def LocalBoundary {L : Type} [Field L] (F : K →+* L) (P c : Γ K → PS) : Prop :=
  ∃ b : PS, ∀ σ, ∀ i ≤ 1, coeff i (c (resGal F σ))=coeff i ((P (resGal F σ)-1)*b)

theorem local_strict {L : Type} [Field L] {F : K →+* L}
    (hp : ActTo 4 P) (hb : LocalBoundary F P c)
    (h1 : ∀ σ, coeff 1 (P (resGal F σ))=0) (σ : Γ L) :
    coeff 0 (c (resGal F σ))=0 ∧
    quotientBit P c (resGal F σ)=coeff 2 (P (resGal F σ)) := by
  obtain ⟨b,hb⟩ := hb
  constructor
  · rw [hb σ 0 (by decide),mul0,map_sub,hp.1,coeff_one,ite_eq_left rfl,sub_self,zero_mul]
  rw [quotientBit,hb σ 1 le_rfl,mul1,map_sub,map_sub,hp.1,h1,coeff_one,coeff_one]
  simp

end AstraTame
#print axioms AstraTame.quotient_char
#print axioms AstraTame.quotient_cup
#print axioms AstraTame.local_strict
