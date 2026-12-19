import ReciprocalSums.DescentCohomology.CTJets

/-!
# Multiplication by u on genuine strict residual jets

The truncated shift acts on the normalized cochains themselves. A
compatible tuple of vectors is recognized by the actual finite recurrence
at each coefficient. No generic freeness of a Selmer group is used.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {n : ℕ}

/-- The truncated right shift, the action of the local parameter u. -/
def rise (n : ℕ) (v : ReciprocalSums.ResidualRepresentations.Vector m D) : ReciprocalSums.ResidualRepresentations.Vector m D
  | 0 => 0
  | j+1 => if j < n then v j else 0

theorem turn_rise (σ : Γ K) (v : ReciprocalSums.ResidualRepresentations.Vector m D) (j : ℕ) (h : j < n) :
    turn P σ (rise n v) (j+1)=turn P σ v j := by
  rw [turn,Finset.sum_range_succ,Nat.sub_self,rise,map_zero,smul_zero,add_zero,turn]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show j+1-i=j-i+1 by omega,rise,ite_eq_left (by omega : j-i < n)]

def forward : Jet m D P I F n →+ Jet m D P I F n where
  toFun v := ⟨fun σ => rise n (v.val σ),by
    obtain ⟨hc,hu,hf,_⟩ := mem_jets.mp v.property
    refine mem_jets.mpr ⟨?_,?_,?_,?_⟩
    · rintro (_|j) hj
      · refine ⟨fun _ => Eventually.of_forall (fun _ => rfl),?_⟩
        intro σ τ
        simp [turn,rise]
      have h : j < n := hj
      refine ⟨?_,?_⟩
      · intro σ
        filter_upwards [(hc j h.le).1 σ] with τ hτ
        rw [rise,rise,ite_eq_left h,ite_eq_left h,hτ]
      intro σ τ
      change rise n (v.val (σ*τ)) (j+1)=rise n (v.val σ) (j+1)+turn P σ (rise n (v.val τ)) (j+1)
      rw [rise,rise,ite_eq_left h,ite_eq_left h,turn_rise _ _ j h]
      exact (hc j h.le).2 σ τ
    · rintro τ hτ (_|j) hj
      · rfl
      rw [rise,ite_eq_left (by omega : j < n),hu _ hτ _ (by omega)]
    · rintro σ (_|j) hj
      · rfl
      rw [rise,ite_eq_left (by omega : j < n),hf _ _ (by omega)]
    rintro σ (_|j) hj
    · omega
    rw [rise,ite_eq_right (by omega : ¬j < n)]⟩
  map_zero' := by
    apply Subtype.ext
    funext σ j
    change rise n (0 : ReciprocalSums.ResidualRepresentations.Vector m D) j=0
    cases j <;> simp [rise]
  map_add' v w := by
    apply Subtype.ext
    funext σ j
    change rise n (v.val σ + w.val σ) j=rise n (v.val σ) j + rise n (w.val σ) j
    cases j with
    | zero => simp [rise]
    | succ j => rw [rise,rise,rise];split <;> simp

theorem forward_zero (v : Jet m D P I F n) (σ : Γ K) : (forward v).val σ 0=0 := rfl

theorem forward_succ (v : Jet m D P I F n) (σ : Γ K) (j : ℕ) (hj : j < n) :
    (forward v).val σ (j+1)=v.val σ j := ite_eq_left hj

/-- A trajectory (v₀,...,v_d), forward v₀=0, forward vᵢ₊₁=vᵢ, has
precisely the digits of its last jet read off from the top slot.
The formula does not need the first equation. -/
theorem coupled (v : ℕ → Jet m D P I F n)
    (hv : ∀ j < n, forward (v (j+1))=v j) (σ : Γ K) (i : ℕ) (hi : i≤n) :
    (v i).val σ n=(v n).val σ i := by
  have h (j : ℕ) (hj : i+j≤n) :
      (v i).val σ n=(v (i+j)).val σ (n-j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega),←hv (i+j) (by omega),
        show n-j=n-(j+1)+1 by omega,forward_succ _ _ _ (by omega),Nat.add_assoc]
  simpa only [Nat.add_sub_of_le hi,Nat.sub_sub_self hi] using h (n-i) (by omega)

theorem first_kernel {v : Jet m D P I F n} (h : forward v=0)
    (hz : ∀ σ, v.val σ n=0) : v=0 := by
  apply Subtype.ext
  funext σ i
  rcases lt_trichotomy i n with hl|he|hg
  · exact (forward_succ v σ i hl).symm.trans
      (congrArg (fun z : Jet m D P I F n => z.val σ (i+1)) h)
  · subst i
    exact hz σ
  exact v.property.2 _ _ hg

scoped instance jetModule : Module (ZMod 2) (Jet m D P I F n) :=
  AddCommGroup.zmodModule (fun v => by
    rw [two_smul]
    apply Subtype.ext
    funext σ i
    exact Subtype.ext ((v.val σ i).property))

def up : Module.End (ZMod 2) (Jet m D P I F n) := forward.toZModLinearMap 2

theorem up_pow (v : Jet m D P I F n) (σ : Γ K) (k i : ℕ) (hi : i≤n) :
    ((up^k) v).val σ i=if k ≤ i then v.val σ (i-k) else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (forward ((up^k) v)).val σ i=_
    cases i with
    | zero => rw [forward_zero,ite_eq_right (by omega : ¬k+1≤0)]
    | succ i =>
      rw [forward_succ _ _ i (by omega),ih i (by omega),Nat.succ_sub_succ]
      simp only [Nat.succ_le_succ_iff]

theorem up_zero (h : ∀ v : Jet m D P I F n, ∀ σ, v.val σ 0=0) :
    (up : Module.End (ZMod 2) (Jet m D P I F n)) ^ n=0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext σ i
  by_cases hi : i≤n
  · change ((up^n) v).val σ i=0
    rw [up_pow _ _ _ _ hi,Nat.sub_eq_zero_of_le hi,h,ite_self]
  exact ((up^n) v).property.2 σ i (by omega)

variable {J : Type} {a : J → Γ K}

/-- Uniform number of coordinates: the index set used here is exactly
the probe of the same labelled outside and distinguished-place condition. -/
theorem Detect.rank [CharZero K] [Finite J] (ha : Detect I F a)
    (hm : m≠0) (hl : m≠1) (hd : D≠0) (hp : ∀ σ, coeff 0 (P σ)=1) (n : ℕ) :
    Module.finrank (ZMod 2) (Jet m D P I F n) ≤ 2*(n+1)*Nat.card J := by
  let := Fintype.ofFinite J
  obtain ⟨_,hκ⟩ := ReciprocalSums.Selmer.cuts_exists hm
  let b := frame hm hl hd hκ.choose_spec.2.1
  let β : Jet m D P I F n →+ (J → Fin (n+1) → ZMod 2 × ZMod 2) := {
    toFun v j i := b (v.val (a j) i)
    map_zero' := by funext _ _; exact map_zero b
    map_add' _ _ := by funext _ _; exact map_add b _ _ }
  have hβ : Function.Injective (β.toZModLinearMap 2) := by
    intro x y h
    apply ha.inject hm hl hd hp n
    funext j i
    exact frame_injective hm hl hd hκ.choose_spec.2.1 (congrFun (congrFun h j) i)
  apply (LinearMap.finrank_le_finrank_of_injective hβ).trans
  simp only [Module.finrank_pi_fintype,Module.finrank_prod,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.card_eq_fintype_card,smul_eq_mul]
  exact le_of_eq (by ring)

end ReciprocalSums.DescentCohomology.Wires
