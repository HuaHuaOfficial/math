import ReciprocalSums.LevelStructures.CrossKAction
import ReciprocalSums.DescentCohomology.CTSpread

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.ResidualRepresentations ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter ReciprocalSums.DescentCohomology.Wires
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

abbrev Board (m₀ m₁ : ℚ) := ℕ → ℕ → Geom m₀ m₁

def wave (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) : Board m₀ m₁ →+ Board m₀ m₁ where
  toFun x i j := ∑ k ∈ Finset.range (b+1), (s σ).choose k •
    ∑ l ∈ Finset.range (n+1), (v σ).choose l • G5.CTSk.act (stable m₀ m₁) (ρ σ).val (x (i+k) (j+l))
  map_zero' := by funext i j;simp
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,G5.CTSk.act_add,nsmul_add,Finset.sum_add_distrib]

theorem wave_apply (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) (x : Board m₀ m₁) (i j : ℕ) :
    wave ρ s v b n σ x i j=∑ k ∈ Finset.range (b+1), (s σ).choose k •
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • G5.CTSk.act (stable m₀ m₁) (ρ σ).val (x (i+k) (j+l)) := rfl

def rows (m₀ m₁ : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : AddSubgroup (Γ K → Board m₀ m₁) where
  carrier := {x |
    (∀ (σ : Γ K) i j, (2:ℕ)^a • x σ i j=0) ∧
    (∀ (σ : Γ K) i j, b < i ∨ n < j → x σ i j=0) ∧
    (∀ i j, Loc (fun σ => x σ i j)) ∧
    (∀ σ ∈ I, x σ=0) ∧ (∀ σ, x (resGal F σ)=0) ∧
    (∀ σ τ, x (σ*τ)=x σ+wave ρ s v b n σ (x τ))}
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

abbrev Strict (m₀ m₁ : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := ↥(rows m₀ m₁ ρ s v I F a b n)

variable (x : Strict m₀ m₁ ρ s v I F a b n)

theorem killed : (2:ℕ)^a • x=0 := by
  apply Subtype.ext
  funext σ i j
  exact x.property.1 σ i j

def slide (r q : ℕ) : Module.End ℤ (Strict m₀ m₁ ρ s v I F a b n) :=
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

def T : Module.End ℤ (Strict m₀ m₁ ρ s v I F a b n) := slide 1 0
def U : Module.End ℤ (Strict m₀ m₁ ρ s v I F a b n) := slide 0 1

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
  | zero => rw [pow_zero,Nat.add_zero] <;> rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,t_apply,ih]
    rw [show i+1+r=i+(r+1) by omega]

theorem u_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((U^r) x).val σ i j=x.val σ i (j+r) := by
  induction r generalizing j with
  | zero => rw [pow_zero,Nat.add_zero] <;> rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,u_apply,ih]
    rw [show j+1+r=j+(r+1) by omega]

theorem t_zero : (T : Module.End ℤ (Strict m₀ m₁ ρ s v I F a b n))^(b+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [t_power]
  exact y.property.2.1 σ _ j (Or.inl (by omega))

theorem u_zero : (U : Module.End ℤ (Strict m₀ m₁ ρ s v I F a b n))^(n+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [u_power]
  exact y.property.2.1 σ i _ (Or.inr (by omega))


def shifts (m₀ m₁ : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ)
    (I : Set (Γ K)) (F : K →+* ℚ_[2]) (a b n : ℕ) :
    ReciprocalSums.DescentCohomology.Wing.Datum (Strict m₀ m₁ ρ s v I F a b n) where
  a := a
  b := b
  n := n
  T := T
  U := U
  killed := killed
  tzero := t_zero
  uzero := u_zero
  swap := LinearMap.ext commute

theorem near : Loc x.val := by
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ i : Fin (b+1), ∀ j : Fin (n+1),
      x.val τ i j=x.val σ i j :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => x.property.2.2.1 i j σ))
  filter_upwards [hh] with τ ht
  funext i j
  by_cases e : b < i ∨ n < j
  · rw [x.property.2.1 _ i j e,x.property.2.1 _ i j e]
  exact ht ⟨i,by omega⟩ ⟨j,by omega⟩

theorem narrow (h : U x=0) (σ : Γ K) (i j : ℕ) (hj : 0<j) : x.val σ i j=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [←u_apply,h];rfl

theorem frozen (h : T x=0) (σ : Γ K) (i j : ℕ) (hi : 0 < i) : x.val σ i j=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [←t_apply,h];rfl

theorem only_anti (h : U x=0) (σ τ : Γ K) (i j : ℕ) :
    wave ρ s v b n σ (x.val τ) i j=∑ k ∈ Finset.range (b+1),
      (s σ).choose k • G5.CTSk.act (stable m₀ m₁) (ρ σ).val (x.val τ (i+k) j) := by
  rw [wave_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [narrow x h τ (i+k) (j+l) (by omega),G5.CTSk.act_zero,nsmul_zero]
  simp

theorem only_tame (h : T x=0) (σ τ : Γ K) (i j : ℕ) :
    wave ρ s v b n σ (x.val τ) i j=∑ l ∈ Finset.range (n+1),
      (v σ).choose l • G5.CTSk.act (stable m₀ m₁) (ρ σ).val (x.val τ i (j+l)) := by
  rw [wave_apply,Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have he (r : ℕ) := frozen x h τ (i+k) (j+r) (by omega)
    simp only [he,G5.CTSk.act_zero,nsmul_zero,Finset.sum_const_zero]
  simp

theorem inert {σ : Γ K} (h : U x=0) (hσ : s σ=0)
    (hr : ∀ v : Geom m₀ m₁, (2:ℕ)^a • v=0 → G5.CTSk.act (stable m₀ m₁) (ρ σ).val v=v) (τ : Γ K) :
    x.val (σ*τ)=x.val σ+x.val τ := by
  rw [x.property.2.2.2.2.2]
  congr 1
  funext i j
  rw [only_anti x h,Finset.sum_eq_single 0]
  · rw [Nat.choose_zero_right,one_smul,add_zero,hr _ (x.property.1 τ i j)]
  · intro k _ hk
    rw [hσ,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk),zero_nsmul]
  simp
end ReciprocalSums.CrossPrime.Triad.Spread
