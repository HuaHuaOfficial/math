import ReciprocalSums.TateRepresentations.TateBracket

/-! Three mod-four directions give every trace-zero layer
of depth ≥2 inside the genuine abstract commutator subgroup. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open Matrix
variable {G : Type*} [Group G] {ρ : G →* T}
def diag₀ : F := !![1,0;0,0]
def up : F := !![0,1;0,0]
def lo : F := !![0,0;1,0]

structure ModFour (ρ : G →* T) : Prop where
  trivial : ∀ g, red (ρ g) = 1
  d : ∃ g, Layer 1 (ρ g) diag₀
  u : ∃ g, Layer 1 (ρ g) up
  l : ∃ g, Layer 1 (ρ g) lo

theorem decompose (x : F) (hx : x.trace=0) :
    x=x 0 0 • (1:F) + x 0 1 • up + x 1 0 • lo := by
  rw [trace_fin_two] at hx
  have he : x 1 1 = x 0 0 := by rw [eq_neg_of_add_eq_zero_right hx,ZMod.neg_eq_self_mod_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,lo,he,smul_eq_mul]

theorem word_mem (g h : G) : word g h ∈ commutator G := by
  rw [word,_root_.mul_inv_rev,←_root_.mul_assoc,←commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

theorem ModFour.second (h : ModFour ρ) (x : F) (hx : x.trace=0) :
    ∃ g ∈ commutator G, Layer 2 (ρ g) x := by
  obtain ⟨a,ha⟩ := h.d
  obtain ⟨b,hb⟩ := h.u
  obtain ⟨c,hc⟩ := h.l
  have e₀ := bracket hb hc
  have e₁ := bracket ha hb
  have e₂ := bracket ha hc
  rw [show up*lo-lo*up=(1:F) by ext i j;fin_cases i <;> fin_cases j <;> decide] at e₀
  rw [show diag₀*up-up*diag₀=up by ext i j;fin_cases i <;> fin_cases j <;> decide] at e₁
  rw [show diag₀*lo-lo*diag₀=lo by ext i j;fin_cases i <;> fin_cases j <;> decide] at e₂
  refine ⟨word b c ^ (x 0 0).val * word a b ^ (x 0 1).val * word a c ^ (x 1 0).val,
    (commutator G).mul_mem ((commutator G).mul_mem
      ((commutator G).pow_mem (word_mem _ _) _) ((commutator G).pow_mem (word_mem _ _) _))
        ((commutator G).pow_mem (word_mem _ _) _),?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,map_pow]
  have h₂ : 0 < 2 := by decide
  have hm := ((e₀.pow h₂ (x 0 0).val).mul (e₁.pow h₂ (x 0 1).val) h₂).mul
    (e₂.pow h₂ (x 1 0).val) h₂
  simpa only [ZMod.natCast_zmod_val,←decompose x hx] using hm

theorem ModFour.layers (h : ModFour ρ) (n : ℕ) (x : F) (hx : x.trace=0) :
    ∃ g ∈ commutator G, Layer (n+2) (ρ g) x := by
  induction n with
  | zero => exact h.second x hx
  | succ n ih =>
    obtain ⟨g,hg,h₀⟩ := ih
    exact ⟨g^2,(commutator G).pow_mem hg _,by rw [map_pow];exact h₀.square (by omega)⟩

end ReciprocalSums.EllipticCurves.TateImage
