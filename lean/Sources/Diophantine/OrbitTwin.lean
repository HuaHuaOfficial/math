import DotsOrbitRepeat

/-! Fix all three two-adic labels while passing to the real closure.
Only the local coordinates are compactified; the real lifts stay unscaled here. -/
namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

def shell (d : ℤ) := Metric.sphere (0:K) ((2:ℝ)^(-d))
def jacket (d f : ℤ) : Set (Tri K) := shell d ×ˢ (shell d ×ˢ shell f)

theorem shell_eq {x : ℚ} (hn : x ≠ 0) {d : ℤ} : (x:K) ∈ shell d ↔ v x = d := by
  rw [shell,Metric.mem_sphere,dist_zero_right,tip_norm x hn]
  constructor
  · intro h
    have h₁ := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h.le
    have h₂ := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h.ge
    omega
  · intro h
    rw [h]

theorem shell_open (d : ℤ) : IsOpen (shell d) :=
  IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))

theorem shell_nz {d : ℤ} {x : K} (hx : x ∈ shell d) : x ≠ 0 := by
  rw [shell,Metric.mem_sphere,dist_zero_right] at hx
  have hu : 0 < ‖x‖ := by rw [hx];exact zpow_pos (by norm_num : (0:ℝ)<2) _
  exact norm_pos_iff.mp hu

theorem jacket_open (d f : ℤ) : IsOpen (jacket d f) :=
  (shell_open d).prod ((shell_open d).prod (shell_open f))

theorem jacket_compact (d f : ℤ) : IsCompact (jacket d f) :=
  (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

def layer (a b : ℚ) (d f : ℤ) : Set (Tri ℝ) :=
  {P | Bright P ∧ sum P = (a:ℝ) ∧ recsum P = (b:ℝ) ∧
    ∃ x : Tri ℚ, liftQ x = P ∧ projK x ∈ jacket d f}

variable {a b : ℚ} {d f : ℤ} {P : Tri ℝ}

theorem rational_transfer {x : Tri ℚ} (hp : Bright (liftQ x))
    (ha : sum (liftQ x) = (a:ℝ)) (hb : recsum (liftQ x) = (b:ℝ)) :
    sum (projK x) = (a:K) ∧ form ((a:K)*b) (projK x) = 0 := by
  have h := recsum_form hp ha hb
  have eq₁ : sum x = a := by
    simp only [sum,liftQ] at ha
    unfold sum
    exact_mod_cast ha
  have eq₂ : form (a*b) x = 0 := by
    simp only [form,sum,dual,liftQ] at h
    unfold form sum dual
    exact_mod_cast h
  have e₁ : sum (projK x) = ((sum x : ℚ):K) := by simp [sum,projK]
  have e₂ : form ((a:K)*b) (projK x) = ((form (a*b) x : ℚ):K) := by
    simp [form,sum,dual,projK]
  rw [e₁,e₂,eq₁,eq₂,Rat.cast_zero]
  exact ⟨rfl,rfl⟩

structure Twin (a b : ℚ) (d f : ℤ) (P : Tri ℝ) (Z : Tri K) : Prop where
  mem : Z ∈ jacket d f
  lin : sum Z = (a:K)
  cub : form ((a:K)*b) Z = 0
  near : ∀ s ∈ 𝓝 P, ∀ t ∈ 𝓝 Z, ∃ x : Tri ℚ, liftQ x ∈ s ∧ projK x ∈ t ∧ liftQ x ∈ layer a b d f

theorem twin (hp : P ∈ closure (layer a b d f)) : ∃ Z, Twin a b d f P Z := by
  obtain ⟨p,hm,ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose x he hk using (fun i => (hm i).2.2.2)
  obtain ⟨Z,hZ,φ,hφ,hK⟩ := (jacket_compact d f).tendsto_subseq hk
  have hT : Tendsto (fun i => projK (x (φ i))) atTop (𝓝 Z) := hK
  have r (i : ℕ) : liftQ (x (φ i)) ∈ layer a b d f := by rw [he]; exact hm _
  have hR : Tendsto (fun i => liftQ (x (φ i))) atTop (𝓝 P) := by
    simp only [he]
    exact ht.comp hφ.tendsto_atTop
  have g (i : ℕ) := rational_transfer (r i).1 (r i).2.1 (r i).2.2.1
  have c : Continuous (sum (R:=K)) := by unfold sum;fun_prop
  have C : Continuous (form ((a:K)*b)) := by unfold form sum dual;fun_prop
  refine ⟨Z,hZ,?_,?_,?_⟩
  · exact tendsto_nhds_unique ((c.tendsto Z).comp hT)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (g i).1.symm))
  · exact tendsto_nhds_unique ((C.tendsto Z).comp hT)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (g i).2.symm))
  intro s hs t ht
  obtain ⟨i,u,v⟩ := ((hR.eventually hs).and (hT.eventually ht)).exists
  exact ⟨_,u,v,r i⟩

#print axioms shell_eq
#print axioms jacket_open
#print axioms rational_transfer
#print axioms twin
end
end DotsLift.Chord.Live