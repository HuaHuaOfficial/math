import DotsOrbitTwin

namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section

variable {a b : ℚ} {d f : ℤ} {P X Y : Tri ℝ} {T U V Z : Tri K}

theorem tube {X : Type*} [TopologicalSpace X] {t z : X} {F : X → X → X → X}
    {B : Set X} (h : Tendsto (fun p : X × X × X => F p.1 p.2.1 p.2.2) (𝓝 (t,t,z)) (𝓝 z))
    (hb : B ∈ 𝓝 z) :
    ∃ u ∈ 𝓝 t, ∃ v ∈ 𝓝 z, ∀ x ∈ u, ∀ y ∈ u, ∀ w ∈ v, F x y w ∈ B := by
  obtain ⟨s₁,h₁,s₂,h₂,hs⟩ := mem_nhds_prod_iff.mp (h hb)
  obtain ⟨s₃,h₃,r,hr,hs'⟩ := mem_nhds_prod_iff.mp h₂
  refine ⟨_,inter_mem h₁ h₃,r,hr,?_⟩
  intro x hx y hy w hw
  exact hs (a:=(x,y,w)) ⟨hx.1,hs' (a:=(y,w)) ⟨hy.2,hw⟩⟩

theorem Twin.belt (hZ : Twin a b d f P Z)
    (ht : form ((a:K)*b) T = 0) (hp : pol ((a:K)*b) T Z ≠ 0) (hn : (a:K) ≠ 0) :
    ∃ u ∈ 𝓝 T, ∃ t ∈ 𝓝 Z,
      ∀ U ∈ u, ∀ V ∈ u, ∀ W ∈ t, step ((a:K)*b) a U V W ∈ jacket d f :=
  tube (F:=step ((a:K)*b) (a:K)) (cont_step ht hp hZ.lin hn) ((jacket_open d f).mem_nhds hZ.mem)

theorem Twin.transport (hZ : Twin a b d f P Z)
    (hX : PairPoint X U) (hY : PairPoint Y V)
    (hx : form ((a:ℝ)*b) X = 0) (hy : form ((a:ℝ)*b) Y = 0)
    {t : Set (Tri K)} (ht : t ∈ 𝓝 Z)
    (hu : ∀ W ∈ t, step ((a:K)*b) a U V W ∈ jacket d f)
    (hf : Bright (move ((a:ℝ)*b) a X Y P))
    (hn : sum (raw ((a:ℝ)*b) X Y P) ≠ 0) :
    move ((a:ℝ)*b) a X Y P ∈ closure (layer a b d f) := by
  let H := (a:ℝ)*b
  let F : Tri ℝ → Tri ℝ := move H a X Y
  have hc : ContinuousAt F P := c_move continuousAt_const continuousAt_const continuousAt_id hn
  have hs : ContinuousAt (fun x => sum (raw H X Y x)) P :=
    c_sum (c_raw continuousAt_const continuousAt_const continuousAt_id)
  rw [mem_closure_iff_nhds]
  intro s h
  have hr : ∀ᶠ x in 𝓝 P, F x ∈ s ∧ Bright (F x) ∧ sum (raw H X Y x) ≠ 0 := by
    exact (hc.eventually h).and ((hc.eventually (bright_around hf)).and (hs.eventually_ne hn))
  obtain ⟨x,⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := hZ.near _ hr _ ht
  have hf₁ : sum (F (liftQ x)) = (a:ℝ) := move_sum h₃
  have hf₂ := move_ok (a:=(a:ℝ)) hx hy (recsum_form h₅.1 h₅.2.1 h₅.2.2.1)
  obtain ⟨z,he,he'⟩ := step_witness hX hY x (a*b) a
  rw [Rat.cast_mul] at he he'
  exact ⟨F (liftQ x),h₁,h₂,hf₁,form_recsum h₂ hf₁ hf₂,z,he,he'.symm ▸ hu _ h₄⟩

theorem Twin.poles (hZ : Twin a b d f P Z) (hn : (a:K) ≠ 0) (hh : (a:K)*b ≠ 1) :
    pol ((a:K)*b) tip0 Z ≠ 0 ∧ pol ((a:K)*b) (rot tip0) Z ≠ 0 ∧
    pol ((a:K)*b) (rot (rot tip0)) Z ≠ 0 := by
  have H (z : Tri K) (h : sum z = (a:K)) (hg : form ((a:K)*b) z = 0)
      (hz : z.2.2 ≠ 0) : pol ((a:K)*b) tip0 z ≠ 0 := by
    have he : dual z = (b:K)*(z.1*z.2.1*z.2.2) := by
      unfold form at hg
      rw [h,mul_assoc] at hg
      exact mul_left_cancel₀ hn (sub_eq_zero.mp hg)
    exact tip_pol h he hn hz hh
  have R (z : Tri K) : sum (rot z) = sum z := by unfold sum rot;dsimp;ring
  have hr : sum (rot Z) = (a:K) := (R Z).trans hZ.lin
  have hr' := (rotate_form _ _).trans hZ.cub
  have h₁ := H Z hZ.lin hZ.cub (shell_nz hZ.mem.2.2)
  have h₂ := H (rot Z) hr hr' (shell_nz hZ.mem.1)
  have h₃ := H (rot (rot Z)) ((R _).trans hr) ((rotate_form _ _).trans hr') (shell_nz hZ.mem.2.1)
  refine ⟨h₁,fun he => h₃ ?_,fun he => h₂ ?_⟩
  · exact (rotate_pol _ tip0 (rot (rot Z))).symm.trans he
  exact (rotate_pol _ tip0 (rot Z)).symm.trans ((rotate_pol _ (rot tip0) (rot (rot Z))).symm.trans he)

#print axioms Twin.belt
#print axioms Twin.transport
#print axioms Twin.poles
end
end DotsLift.Chord.Live