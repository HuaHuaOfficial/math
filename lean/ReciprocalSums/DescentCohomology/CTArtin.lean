import ReciprocalSums.DescentCohomology.CTShift
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Actual two-variable strict cocycles on geometric torsion

The entry (i,j) of a board is the coefficient of t^(b-i)u^(n-j).
Entries outside the bounds are zero. The two translations thus multiply
by t and u. The twist at a Galois element is the binomial expansion
(1+t)^s (1+u)^v on this board. No field or auxiliary group is replaced
when the precision changes.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.SelmerCompanions ReciprocalSums.ResidualRepresentations
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter ReciprocalSums.DescentCohomology.Wires
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

abbrev Board (m D : K) := ℕ → ℕ → Geom m D

def wave (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) : Board m D →+ Board m D where
  toFun x i j := ∑ k ∈ Finset.range (b+1), (s σ).choose k •
    ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m D σ (x (i+k) (j+l))
  map_zero' := by funext i j;simp
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,ReciprocalSums.SelmerCompanions.act_add,smul_add,Finset.sum_add_distrib]

theorem wave_apply (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) (x : Board m D) (i j : ℕ) :
    wave s v b n σ x i j=∑ k ∈ Finset.range (b+1), (s σ).choose k •
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m D σ (x (i+k) (j+l)) := rfl

def rows (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : AddSubgroup (Γ K → Board m D) where
  carrier := {x |
    (∀ (σ : Γ K) i j, (2:ℕ)^a • x σ i j=0) ∧
    (∀ (σ : Γ K) i j, b < i ∨ n < j → x σ i j=0) ∧
    (∀ i j, Loc (fun σ => x σ i j)) ∧
    (∀ σ ∈ I, x σ=0) ∧ (∀ σ, x (resGal F σ)=0) ∧
    (∀ σ τ, x (σ*τ)=x σ+wave s v b n σ (x τ))}
  zero_mem' := by
    refine ⟨?_,fun _ _ _ _ => rfl, fun _ _ _ => Eventually.of_forall (fun _ => rfl),
      fun _ _ => rfl,fun _ => rfl,?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨hx,tx,cx,ux,fx,wx⟩ ⟨hy,ty,cy,uy,fy,wy⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.add_apply,smul_add,hx,hy,add_zero]
    · simp only [Pi.add_apply,tx _ _ _ h,ty _ _ _ h,add_zero]
    · filter_upwards [cx i j σ,cy i j σ] with τ he he'
      exact congrArg₂ (·+·) he he'
    · simp only [Pi.add_apply,ux _ h,uy _ h,add_zero]
    · simp only [Pi.add_apply,fx,fy,add_zero]
    simp only [Pi.add_apply,wx,wy,map_add]
    rw [add_add_add_comm]
  neg_mem' := by
    rintro x ⟨hx,tx,cx,ux,fx,wx⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.neg_apply,smul_neg,hx,neg_zero]
    · simp only [Pi.neg_apply,tx _ _ _ h,neg_zero]
    · filter_upwards [cx i j σ] with τ he
      exact congrArg Neg.neg he
    · simp only [Pi.neg_apply,ux _ h,neg_zero]
    · simp only [Pi.neg_apply,fx,neg_zero]
    simp only [Pi.neg_apply,wx,map_neg,neg_add_rev,add_comm]

abbrev Strict (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := ↥(rows m D s v I F a b n)

variable (x : Strict m D s v I F a b n)

theorem killed : (2:ℕ)^a • x=0 := by
  apply Subtype.ext
  funext σ i j
  exact x.property.1 σ i j

def slide (r q : ℕ) : Module.End ℤ (Strict m D s v I F a b n) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := ⟨fun σ i j => x.val σ (r+i) (q+j),by
      obtain ⟨hx,tx,cx,ux,fx,wx⟩ := x.property
      refine ⟨fun _ _ _ => hx _ _ _,fun σ i j h => tx _ _ _ (by omega),
        fun _ _ => cx _ _,fun σ h => ?_,fun σ => ?_,fun σ τ => ?_⟩
      · simp only [ux σ h,Pi.zero_apply]; rfl
      · simp only [fx σ,Pi.zero_apply]; rfl
      funext i j
      simp only [wx,Pi.add_apply,wave_apply,Nat.add_assoc]⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

def T : Module.End ℤ (Strict m D s v I F a b n) := slide 1 0
def U : Module.End ℤ (Strict m D s v I F a b n) := slide 0 1

theorem t_apply (σ : Γ K) (i j : ℕ) : (T x).val σ i j=x.val σ (i+1) j := by
  change x.val σ (1+i) (0+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 i]

theorem u_apply (σ : Γ K) (i j : ℕ) : (U x).val σ i j=x.val σ i (j+1) := by
  change x.val σ (0+i) (1+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 j]

theorem commute : T (U x)=U (T x) := by
  apply Subtype.ext
  funext σ i j
  rw [t_apply,u_apply,u_apply,t_apply]

theorem t_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((T^r) x).val σ i j=x.val σ (i+r) j := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,t_apply,ih]
    rw [show i+1+r=i+(r+1) by omega]

theorem u_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((U^r) x).val σ i j=x.val σ i (j+r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,u_apply,ih]
    rw [show j+1+r=j+(r+1) by omega]

theorem t_zero : (T : Module.End ℤ (Strict m D s v I F a b n))^(b+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [t_power]
  exact y.property.2.1 σ _ j (Or.inl (by omega))

theorem u_zero : (U : Module.End ℤ (Strict m D s v I F a b n))^(n+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [u_power]
  exact y.property.2.1 σ i _ (Or.inr (by omega))

end ReciprocalSums.DescentCohomology.Artin
