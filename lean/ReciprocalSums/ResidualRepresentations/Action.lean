import ReciprocalSums.ResidualRepresentations.Complex

/-!
# The geometric action on truncated coefficient sequences
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS} {n : ℕ}

theorem move_mul (σ τ : Γ K) :
    move (m:=m) (D:=D) (σ*τ)=(move σ).comp (move τ) := by
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext (ReciprocalSums.SelmerCompanions.act_mul σ τ x.val)

theorem move_loc (u : fiber m D) : Loc (fun σ : Γ K => move σ u) := by
  intro σ
  filter_upwards [ReciprocalSums.SelmerCompanions.cocycle_locally_constant (ReciprocalSums.SelmerCompanions.boundary m D u.val) σ] with τ ht
  rw [ReciprocalSums.SelmerCompanions.boundary_apply,ReciprocalSums.SelmerCompanions.boundary_apply] at ht
  exact Subtype.ext (sub_left_inj.mp ht)

theorem turn_loc (hp : ActTo n P) (v : Vector m D) (i : ℕ) (hi : i≤n) :
    Loc (fun σ => turn P σ v i) := by
  intro σ
  have hc : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, coeff j.val (P τ)=coeff j.val (P σ) :=
    fun j => (hp.2 j.val (by omega)).1 σ
  have hm : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, move τ (v (i-j.val))=move σ (v (i-j.val)) :=
    fun _ => move_loc _ _
  filter_upwards [eventually_all.mpr hc,eventually_all.mpr hm] with τ hτ hτ'
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg₂ (fun a : ZMod 2 => fun x : fiber m D => a.val • x)
    (hτ ⟨j,Finset.mem_range.mp hj⟩) (hτ' ⟨j,Finset.mem_range.mp hj⟩)

variable [CharZero K] (hm : m≠0) (hl : m≠1) (hd : D≠0)
include hm hl hd

theorem eq_all {x y : fiber m D} (h : ∀ f : fiber m D →+ ZMod 2, f x=f y) : x=y := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι K m) (show 0<2 by decide)
  apply frame_injective hm hl hd hr
  exact Prod.ext (h (low hm hl hd hr)) (h (high hm hl hd hr))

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

theorem turn_one (h : P 1=1) (v : Vector m D) : turn P 1 v=v :=
  turn_fixed hm hl hd h (fun x => Subtype.ext (ReciprocalSums.SelmerCompanions.act_one x.val)) v

end ReciprocalSums.ResidualRepresentations
