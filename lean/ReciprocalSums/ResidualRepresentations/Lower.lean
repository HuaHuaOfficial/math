import ReciprocalSums.TameSymbols.Precision

/-!
# Passing across a nontrivial residual extension

After the quotient has been matched by a boundary, subtract just its
off-diagonal contribution. This exposes the invariant line as a genuine
scalar cocycle up to the precision already attained in the quotient.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology

variable {K : Type} [Field K] {n : ℕ} {P a b : Γ K → PS} {e : Γ K → ZMod 2}

def Upper (n : ℕ) (P : Γ K → PS) (e : Γ K → ZMod 2) (a b : Γ K → PS) : Prop :=
  ∀ i ≤ n, Loc (fun σ => coeff i (a σ)) ∧
    ∀ σ τ, coeff i (a (σ*τ))=coeff i (a σ+P σ*(a τ+C (e σ)*b τ))

def correction (P : Γ K → PS) (e : Γ K → ZMod 2) (a : Γ K → PS) (w : PS)
    (σ : Γ K) : PS := a σ-P σ*(C (e σ)*w)

theorem lower_action (hp : ActTo n P) (he : CharOn ⊤ e) (hc : Upper n P e a b)
    {w : PS} (hb : ∀ τ, ∀ i ≤ n, coeff i (b τ)=coeff i ((P τ-1)*w)) :
    CocTo n P (correction P e a w) := by
  intro i hi
  constructor
  · intro σ
    have ht : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, coeff j.val (P τ)=coeff j.val (P σ) :=
      fun j => (hp.2 j.val (by omega)).1 σ
    filter_upwards [(hc i hi).1 σ,eventually_all.mpr ht,he.1 σ] with τ hτ hτ' hv
    rw [correction,correction,map_sub,map_sub,hτ,hv]
    exact congrArg (fun u => coeff i (a σ)-u) (coeff_right
      (fun j hj => hτ' ⟨j,by omega⟩) _)

  intro σ τ
  have hmul : ∀ j ≤ i, coeff j (P (σ*τ))=coeff j (P σ * P τ) :=
    fun j hj => (hp.2 _ (hj.trans hi)).2 σ τ
  have hrep : coeff i (a σ+P σ*(a τ+C (e σ)*b τ))=
      coeff i (a σ+P σ*(a τ+C (e σ)*((P τ-1)*w))) := by
    rw [mul_add,mul_add,←mul_assoc (P σ) (C (e σ)),←mul_assoc (P σ) (C (e σ)),
      map_add,map_add,map_add,map_add,mul_comm _ (b τ),mul_comm _ ((P τ-1)*w),
      coeff_right (fun j hj => hb τ j (hj.trans hi))]
  rw [correction,map_sub,(hc i hi).2,hrep,coeff_right hmul,he.2 σ (Subgroup.mem_top _)
    τ (Subgroup.mem_top _),map_add C,←map_sub,correction,correction]
  congr 1
  ring

theorem corrected_iff (x p u v t : PS) :
    coeff n (x-p*(t*v))=coeff n ((p-1)*u) ↔
      coeff n x=coeff n (p*(u+t*v)-u) := by
  rw [map_sub,sub_eq_iff_eq_add,←map_add]
  ring

end ReciprocalSums.ResidualRepresentations
