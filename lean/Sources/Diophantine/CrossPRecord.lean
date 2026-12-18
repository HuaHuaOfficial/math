import DotsCrossPWall
import DotsCrossGLeaf
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Bank
open AstraSelmer (Γ resGal)
open DotsCurve.Tower Filter Artin
open scoped Classical
local notation "k" => ℚ_[2]

variable {K:Type} [Field K] {m D:K}
    {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k} {a b n e N:ℕ}
    {x:Cell m D s v I F a b n}

def straight : Cell m D s v I F a b n →+ Row m D where
  toFun y σ j:=y.val σ 0 j
  map_zero':=rfl
  map_add' _ _:=rfl

theorem straight_at (y:Cell m D s v I F a b n) (σ:Γ K) (j:ℕ) :
    straight y σ j=y.val σ 0 j := rfl

theorem strict_at (y:Cell m D s v I F a b n) (σ:Γ k) :
    straight y (resGal F σ)=0 := by
  funext j
  rw [straight_at,y.property.2.2.2.2.1]
  rfl

theorem strict_off (y:Cell m D s v I F a b n) (σ:Γ K) (h:σ∈I) :
    straight y σ=0 := by
  funext j
  rw [straight_at,y.property.2.2.2.1 σ h]
  rfl

theorem fixed_columns (hT:T x=0) (σ:Γ K) (j l:ℕ) (hj:j≠0) :
    x.val σ j l=0 := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj
  rw [←t_apply,hT]
  rfl

theorem central_step (y:Cell m D s v I F a b n) (d:ℕ) :
    straight ((U^d) y)=move m D d (straight y) := by
  funext σ j
  rw [straight_at,u_power]
  rfl


theorem reflect_strict (hT:T x=0) (he:straight x=0) :
    (2:ℕ) • x=0 := by
  have h₀:x=0:=by
    apply Subtype.ext
    funext σ i j
    by_cases hi:i=0
    · subst i
      exact congrFun (congrFun he σ) j
    exact fixed_columns hT σ _ _ hi
  rw [h₀,smul_zero]

theorem central_cocycle (hT:T x=0) (σ τ:Γ K) :
    straight x (σ*τ)=straight x σ+skew m D v (n+1) σ (straight x τ) := by
  funext j
  rw [straight_at,x.property.2.2.2.2.2,Pi.add_apply,Pi.add_apply,wave_apply,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp only [Nat.choose_zero_right,one_smul,zero_add,Pi.add_apply,straight_at,skew_apply]
  intro i _ hi
  simp only [zero_add,fixed_columns hT τ i _ hi,act_zero]
  have hz : (∑ l∈Finset.range (n+1), (v σ).choose l • (0:Geom m D)) = 0 :=
    Finset.sum_eq_zero fun _ _ => smul_zero _
  exact (congrArg (fun Y:Geom m D => (s σ).choose i • Y) hz).trans (smul_zero _)

def portion (e:ℕ) : Cell m D s v I F a b n →+ Row m D :=
  (2:ℕ)^(a-e) • straight (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n)

theorem portion_bound (e:ℕ) (y:Cell m D s v I F a b n) :
    (2:ℕ)^e • portion e y=0 := by
  change (2:ℕ)^e • ((2:ℕ)^(a-e) • straight y)=0
  rw [←mul_smul,←pow_add]
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show a≤e+(a-e) by omega)
  rw [hd,pow_add,mul_comm,mul_smul,←map_nsmul,killed,map_zero,smul_zero]

theorem portion_down (y:Cell m D s v I F a b n) (h:e+1≤a) :
    (2:ℕ) • portion (e+1) y=portion e y := by
  change (2:ℕ) • ((2:ℕ)^(a-(e+1)) • straight y)=(2:ℕ)^(a-e) • straight y
  rw [←mul_smul,←pow_succ',show a-(e+1)+1=a-e by omega]

theorem portion_step (y:Cell m D s v I F a b n) (d e:ℕ) :
    portion e ((U^d) y)=move m D d (portion e y) := by
  change (2:ℕ)^(a-e) • straight ((U^d) y)=move m D d ((2:ℕ)^(a-e) • straight y)
  rw [central_step,map_nsmul]

theorem portion_cocycle (hT:T x=0) (hN:N≤n+1)
    (h:portion e x∈lane m D N) (σ τ:Γ K) :
    portion e x (σ*τ)=portion e x σ+skew m D v N σ (portion e x τ) := by
  have hh:∀j,N≤j→portion e x τ j=0:=h τ
  rw [skew_raise v hh hN]
  change (2:ℕ)^(a-e) • straight x (σ*τ)=
    (2:ℕ)^(a-e) • straight x σ+skew m D v (n+1) σ ((2:ℕ)^(a-e) • straight x τ)
  rw [central_cocycle hT,smul_add,map_nsmul]

theorem portion_loc (e:ℕ) (y:Cell m D s v I F a b n) (j:ℕ) :
    Loc (fun σ=>portion e y σ j) := by
  intro σ
  filter_upwards [y.property.2.2.1 0 j σ] with τ hτ
  change (2:ℕ)^(a-e) • straight y τ j=(2:ℕ)^(a-e) • straight y σ j
  rw [straight_at,straight_at,hτ]

theorem portion_strict (e:ℕ) (y:Cell m D s v I F a b n) (σ:Γ k) :
    portion e y (resGal F σ)=0 := by
  change (2:ℕ)^(a-e) • straight y (resGal F σ)=0
  rw [strict_at,smul_zero]

theorem portion_off (e:ℕ) (y:Cell m D s v I F a b n) (σ:Γ K) (h:σ∈I) :
    portion e y σ=0 := by
  change (2:ℕ)^(a-e) • straight y σ=0
  rw [strict_off y σ h,smul_zero]


#print axioms reflect_strict
#print axioms portion_strict
#print axioms portion_cocycle
#print axioms portion_step
end DotsLift.CrossPrime.Triad.Bank
end
