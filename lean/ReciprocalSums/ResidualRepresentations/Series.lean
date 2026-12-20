import ReciprocalSums.ResidualRepresentations.Basis
import ReciprocalSums.TameSymbols.Precision

/-!
# The twist of coefficient sequences in geometric two-torsion

Convolution is defined in the point group itself. The sieve of
invariant and quotient coordinates is a consequence of the actual
Galois action.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts)
open ReciprocalSums.TameSymbols PowerSeries
open scoped Classical
variable {K : Type} [Field K] {m D : K}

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

variable [CharZero K] (hm : m≠0) (hl : m≠1) (hd : D≠0)
    {r : Ω K} (hr : r^2=ι K m) {κ : Quad K}

abbrev low := readHom hm hl hd hr
abbrev high := readHom hm hl hd hr+readHom hm hl hd (ReciprocalSums.SelmerCompanions.neg_root hr)

theorem high_turn (hκ : Cuts m κ) (P : Γ K → PS) (σ : Γ K) (v : Vector m D) :
    line (high hm hl hd hr) (turn P σ v)=P σ*line (high hm hl hd hr) v := by
  rw [line_turn]
  congr 1
  apply PowerSeries.ext
  intro i
  rw [coeff_line,coeff_line,AddMonoidHom.comp_apply]
  exact congrArg Prod.snd (frame_move hm hl hd hr hκ σ (v i))

theorem low_turn (hκ : Cuts m κ) (P : Γ K → PS) (σ : Γ K) (v : Vector m D) :
    line (low hm hl hd hr) (turn P σ v)=P σ*(line (low hm hl hd hr) v+
      C (bits κ σ)*line (high hm hl hd hr) v) := by
  rw [line_turn]
  congr 1
  apply PowerSeries.ext
  intro i
  rw [coeff_line,map_add,coeff_C_mul,coeff_line,coeff_line,AddMonoidHom.comp_apply]
  exact congrArg Prod.fst (frame_move hm hl hd hr hκ σ (v i))

end ReciprocalSums.ResidualRepresentations
