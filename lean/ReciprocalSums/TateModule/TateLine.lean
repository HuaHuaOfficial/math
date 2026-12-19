import ReciprocalSums.TateModule.TateCoset

/-! A common eigenline forces the first derived group to be unipotent. -/
set_option autoImplicit false
namespace ReciprocalSums.TateModule
open Matrix Module
open scoped commutatorElement
variable {k G : Type*} [Field k] [Group G] (ρ : G →* Two k)
  (v : Fin 2 → k)

def fixes : Subgroup G where
  carrier := {g | ρ g *ᵥ v=v}
  one_mem' := by change ρ 1 *ᵥ v=v; rw [map_one,Matrix.one_mulVec]
  mul_mem' := by
    intro g h hg hh
    change ρ g *ᵥ v=v at hg
    change ρ h *ᵥ v=v at hh
    change ρ (g*h) *ᵥ v=v
    rw [map_mul,← Matrix.mulVec_mulVec,hh,hg]
  inv_mem' := by
    intro g hg
    change ρ g *ᵥ v=v at hg
    change ρ g⁻¹ *ᵥ v=v
    calc
      _ = ρ g⁻¹ *ᵥ (ρ g *ᵥ v) := by rw [hg]
      _ = _ := by rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]

theorem fixed_trace (A : Two k) (ha : A.det=1) (hn : v≠0) (he : A *ᵥ v=v) :
    A.trace=2 := by
  have hd : (A-1).det=0 := by
    by_contra h
    apply hn
    exact Matrix.eq_zero_of_mulVec_eq_zero h (by rw [Matrix.sub_mulVec,he,Matrix.one_mulVec,sub_self])
  simp [Matrix.det_fin_two,Matrix.one_apply] at hd ha
  rw [Matrix.trace_fin_two]
  linear_combination ha-hd

theorem fixes_comm (H : Subgroup G)
    (h : ∀ g ∈ H, ∃ a : k, ρ g *ᵥ v=a • v) : ⁅H,H⁆ ≤ fixes ρ v := by
  apply Subgroup.commutator_le.mpr
  intro g hg f hf
  let z := (f*g)⁻¹
  obtain ⟨a,ha⟩ := h g hg
  obtain ⟨b,hb⟩ := h f hf
  obtain ⟨c,hc⟩ := h z (H.inv_mem (H.mul_mem hf hg))
  have hh : ρ (f*g*z) *ᵥ v = v := by
    unfold z
    rw [mul_inv_cancel,map_one,Matrix.one_mulVec]
  change ρ ⁅g,f⁆ *ᵥ v=v
  rw [show ⁅g,f⁆ = g*f*z by rw [commutatorElement_def];unfold z;rw [_root_.mul_inv_rev,mul_assoc (g*f)]]
  refine Eq.trans ?_ hh
  simp only [map_mul,← Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,ha,hb]
  rw [smul_comm a b]

theorem no_line (H : Subgroup G)
    (h : ∃ g ∈ ⁅⁅H,H⁆,⁅H,H⁆⁆, ρ g≠1) (hn : v≠0) :
    ¬∀ g ∈ H, ∃ a : k, ρ g *ᵥ v=a • v := by
  intro hv
  have hd : ∀ g ∈ ⁅H,H⁆, (ρ g).det=1 := fun _ hg => det_derived ρ H hg
  have ht : ∀ g ∈ ⁅H,H⁆, (ρ g).trace=2 :=
    fun g hg => fixed_trace v (ρ g) (hd g hg) hn (fixes_comm ρ v H hv hg)
  obtain ⟨g,hg,he⟩ := h
  exact he (unipotent_closure ρ _ hd ht hg)

theorem no_subspace (H : Subgroup G) (h : ∃ g ∈ ⁅⁅H,H⁆,⁅H,H⁆⁆, ρ g≠1)
    (S : Submodule k (Fin 2 → k)) (hs : ∀ g ∈ H, ∀ w ∈ S, ρ g *ᵥ w ∈ S) :
    S=⊥ ∨ S=⊤ := by
  by_cases ht : 2 ≤ finrank k S
  · exact .inr (Submodule.eq_of_le_of_finrank_le le_top (by simpa using ht))
  by_cases hb : S=⊥
  · exact .inl hb
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have he : k ∙ x=S :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (by rw [finrank_span_singleton hn];omega)
  exfalso
  apply no_line ρ x H h hn
  intro g hg
  have hs' := hs g hg x hx
  rw [← he,Submodule.mem_span_singleton] at hs'
  obtain ⟨c,hc⟩ := hs'
  exact ⟨c,hc.symm⟩

end ReciprocalSums.TateModule
