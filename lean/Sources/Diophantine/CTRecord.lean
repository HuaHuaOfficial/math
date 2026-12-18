import DotsCTCurb
import DotsCTLeaf
import AstraIsoGeom

/-!
# The actual E-valued central cochain from a strict J-valued board

Only the geometric dual isogeny is used.  The one factor of two for
its kernel is retained in the reverse inequality.  Zero of T is an
equality in the actual finite cell, not only an equality of some
specialized linear forms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCT.Bank
open DotsCurve DotsCurve.Tower AstraSelmer Filter G5.AstraIso Artin
open scoped Classical
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] [CharZero K] {m:K} (hm:m≠0) (hl:m≠1)
    {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k} {a b n e N:ℕ}
    {x:Cell m (-1) s v I F a b n}

def straight : Cell m (-1) s v I F a b n →+ Row m where
  toFun y σ j:=dual hm hl (D:=(-1:K)) rfl (y.val σ 0 j)
  map_zero':=by funext σ j;exact map_zero _
  map_add' _ _:=by funext σ j;exact map_add _ _ _

theorem straight_at (y:Cell m (-1) s v I F a b n) (σ:Γ K) (j:ℕ) :
    straight hm hl y σ j=dual hm hl (D:=(-1:K)) rfl (y.val σ 0 j) := rfl

theorem strict_at (y:Cell m (-1) s v I F a b n) (σ:Γ k) :
    straight hm hl y (resGal F σ)=0 := by
  funext j
  rw [straight_at,y.property.2.2.2.2.1]
  exact map_zero _

theorem strict_off (y:Cell m (-1) s v I F a b n) (σ:Γ K) (h:σ∈I) :
    straight hm hl y σ=0 := by
  funext j
  rw [straight_at,y.property.2.2.2.1 σ h]
  exact map_zero _

theorem fixed_columns (hT:T x=0) (σ:Γ K) (j l:ℕ) (hj:j≠0) :
    x.val σ j l=0 := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj
  rw [←t_apply,hT]
  rfl

theorem central_step (y:Cell m (-1) s v I F a b n) (d:ℕ) :
    straight hm hl ((U^d) y)=move m d (straight hm hl y) := by
  funext σ j
  rw [straight_at,u_power]
  rfl

theorem reflect_strict (hT:T x=0) (he:straight hm hl x=0) :
    (2:ℕ) • x=0 := by
  apply Subtype.ext
  funext σ i j
  change (2:ℕ) • x.val σ i j=0
  by_cases hi:i=0
  · subst i
    have h : dual hm hl (D:=(-1:K)) rfl (x.val σ 0 j)=0 :=
      congrFun (congrFun he σ) j
    rw [two_smul,←geo_dual hm hl (D:=(-1:K)) rfl,h,map_zero]
  rw [fixed_columns hT σ _ _ hi,smul_zero]

theorem central_cocycle (hT:T x=0) (σ τ:Γ K) :
    straight hm hl x (σ*τ)=straight hm hl x σ+skew m v (n+1) σ (straight hm hl x τ) := by
  funext j
  rw [straight_at,x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,map_add,wave_apply,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp only [Nat.choose_zero_right,one_smul,zero_add,map_sum,map_nsmul,Pi.add_apply,
      straight_at,skew_apply]
    exact congrArg (_+·) (Finset.sum_congr rfl fun l _=>
      congrArg (fun P:Geom m=>(v σ).choose l • P) (dual_action hm hl rfl σ (x.val τ 0 (j+l))))
  intro i _ hi
  simp only [zero_add,fixed_columns hT τ i _ hi,AstraJ.act_zero,smul_zero,Finset.sum_const_zero]

def portion (e:ℕ) : Cell m (-1) s v I F a b n →+ Row m :=
  (2:ℕ)^(a-e) • straight (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) hm hl

theorem portion_bound (e:ℕ) (y:Cell m (-1) s v I F a b n) :
    (2:ℕ)^e • portion hm hl e y=0 := by
  change (2:ℕ)^e • ((2:ℕ)^(a-e) • straight hm hl y)=0
  rw [←mul_smul,←pow_add]
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show a≤e+(a-e) by omega)
  rw [hd,pow_add,mul_comm,mul_smul,←map_nsmul,killed,map_zero,smul_zero]

theorem portion_down (y:Cell m (-1) s v I F a b n) (h:e+1≤a) :
    (2:ℕ) • portion hm hl (e+1) y=portion hm hl e y := by
  change (2:ℕ) • ((2:ℕ)^(a-(e+1)) • straight hm hl y)=(2:ℕ)^(a-e) • straight hm hl y
  rw [←mul_smul,←pow_succ',show a-(e+1)+1=a-e by omega]

theorem portion_step (y:Cell m (-1) s v I F a b n) (d e:ℕ) :
    portion hm hl e ((U^d) y)=move m d (portion hm hl e y) := by
  change (2:ℕ)^(a-e) • straight hm hl ((U^d) y)=move m d ((2:ℕ)^(a-e) • straight hm hl y)
  rw [central_step,map_nsmul]

theorem portion_cocycle (hT:T x=0) (hN:N≤n+1)
    (h:portion hm hl e x∈lane m N) (σ τ:Γ K) :
    portion hm hl e x (σ*τ)=portion hm hl e x σ+skew m v N σ (portion hm hl e x τ) := by
  have hh:∀j,N≤j→portion hm hl e x τ j=0:=h τ
  rw [skew_raise v hh hN]
  change (2:ℕ)^(a-e) • straight hm hl x (σ*τ)=
    (2:ℕ)^(a-e) • straight hm hl x σ+skew m v (n+1) σ ((2:ℕ)^(a-e) • straight hm hl x τ)
  rw [central_cocycle hm hl hT,smul_add,map_nsmul]

theorem portion_loc (e:ℕ) (y:Cell m (-1) s v I F a b n) (j:ℕ) :
    Loc (fun σ=>portion hm hl e y σ j) := by
  intro σ
  filter_upwards [y.property.2.2.1 0 j σ] with τ hτ
  change (2:ℕ)^(a-e) • straight hm hl y τ j=(2:ℕ)^(a-e) • straight hm hl y σ j
  rw [straight_at,straight_at,hτ]

theorem portion_strict (e:ℕ) (y:Cell m (-1) s v I F a b n) (σ:Γ k) :
    portion hm hl e y (resGal F σ)=0 := by
  change (2:ℕ)^(a-e) • straight hm hl y (resGal F σ)=0
  rw [strict_at,smul_zero]

theorem portion_off (e:ℕ) (y:Cell m (-1) s v I F a b n) (σ:Γ K) (h:σ∈I) :
    portion hm hl e y σ=0 := by
  change (2:ℕ)^(a-e) • straight hm hl y σ=0
  rw [strict_off hm hl y σ h,smul_zero]

#print axioms portion_strict
#print axioms portion_loc
#print axioms portion_off
#print axioms strict_at
#print axioms strict_off
#print axioms fixed_columns
#print axioms central_step
#print axioms reflect_strict
#print axioms central_cocycle
#print axioms portion_bound
#print axioms portion_down
#print axioms portion_step
#print axioms portion_cocycle
end DotsCT.Bank
end
