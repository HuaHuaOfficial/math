import DotsH2Coefficients

/-! Explicit continuous Bockstein for a single Galois 1-cocycle on
the split cubic. No generic H² comparison or local-global theorem
is used in the construction or in the exactness calculation. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Filter
open scoped Classical Topology
variable {m : ℚ} (hm : m≠0) (hl : m≠1) (f : ZOne m)

def halfRep (σ : Γ ℚ) : Geom m :=
  (geometric_half hm hl (f.val σ)).choose

theorem halfRep_add (σ : Γ ℚ) :
    halfRep hm hl f σ+halfRep hm hl f σ=f.val σ :=
  (geometric_half hm hl (f.val σ)).choose_spec

theorem halfRep_lc (σ : Γ ℚ) :
    ∀ᶠ τ in 𝓝 σ, halfRep hm hl f τ=halfRep hm hl f σ := by
  filter_upwards [cocycle_locally_constant f σ] with τ h
  exact congrArg (fun P => (geometric_half hm hl P).choose) h

def bockstein2 (σ τ : Γ ℚ) : GeomTwo m :=
  ⟨halfRep hm hl f σ+act m σ (halfRep hm hl f τ)-halfRep hm hl f (σ*τ),by
    change (2:ℕ) • (halfRep hm hl f σ+act m σ (halfRep hm hl f τ)-halfRep hm hl f (σ*τ))=0
    rw [smul_sub,smul_add,two_smul,two_smul,two_smul,←act_add,
      halfRep_add,halfRep_add,halfRep_add,cocycle,add_comm,sub_self]⟩

theorem obstruction_central : CentralTwo (bockstein2 hm hl f) := by
  constructor
  · intro p
    have hu : ∀ᶠ s : Γ ℚ in 𝓝 p.1,
        act m s (halfRep hm hl f p.2)=act m p.1 (halfRep hm hl f p.2) := by
      filter_upwards [cocycle_locally_constant (boundary m (halfRep hm hl f p.2)) p.1]
        with s hs
      rw [boundary_apply,boundary_apply] at hs
      exact sub_left_inj.mp hs
    have h1 := (continuous_fst.continuousAt (x:=p)).tendsto
    have h2 := (continuous_snd.continuousAt (x:=p)).tendsto
    have h3 := (continuous_mul.continuousAt (x:=p)).tendsto
    filter_upwards [h1.eventually (halfRep_lc hm hl f p.1),
      h2.eventually (halfRep_lc hm hl f p.2),
      h3.eventually (halfRep_lc hm hl f (p.1*p.2)),h1.eventually hu] with t a b c d
    apply Subtype.ext
    dsimp only [bockstein2]
    rw [a,b,c,d]
  intro σ τ υ
  apply Subtype.ext
  have he := geom_two_fixed hm hl (bockstein2 hm hl f τ υ) σ
  change (bockstein2 hm hl f σ τ).val+(bockstein2 hm hl f (σ*τ) υ).val=
    (bockstein2 hm hl f τ υ).val+(bockstein2 hm hl f σ (τ*υ)).val
  rw [←he]
  dsimp only [bockstein2]
  rw [act_sub,act_add,act_mul,mul_assoc]
  abel

theorem obstruction_preimage (hc : CentralSplit (bockstein2 hm hl f)) :
    ∃ g : ZOne m, (2:ℕ) • g=f := by
  obtain ⟨b,hb,he⟩ := hc
  let r := halfRep hm hl f
  let y := fun σ => r σ-(b σ).val
  have hy (σ τ : Γ ℚ) : y (σ*τ)=act m σ (y τ)+y σ := by
    have ho : r σ+act m σ (r τ)-r (σ*τ)=(b σ).val+(b τ).val-(b (σ*τ)).val :=
      congrArg Subtype.val (he σ τ)
    unfold y
    rw [act_sub,geom_two_fixed hm hl]
    rw [sub_eq_iff_eq_add] at ho
    have hr := eq_sub_of_add_eq' ho.symm
    rw [hr]
    abel
  have h1 : y 1=0 := by
    have h := hy 1 1
    rw [one_mul,act_one] at h
    exact add_left_cancel (show y 1+y 1=y 1+0 by rw [add_zero];exact h.symm)
  have hz : ∀ᶠ σ in 𝓝 (1:Γ ℚ), y σ=0 := by
    filter_upwards [halfRep_lc hm hl f 1,hb 1] with σ hs ht
    unfold y r
    rw [hs,ht]
    exact h1
  refine ⟨⟨y,hy,hz⟩,Subtype.ext (funext fun σ => ?_)⟩
  change (2:ℕ) • y σ=f.val σ
  rw [show y σ=r σ-(b σ).val by rfl,smul_sub,
    show (2:ℕ) • (b σ).val=0 from (b σ).property,sub_zero,two_smul]
  exact halfRep_add hm hl f σ

end DotsCurve
#print axioms DotsCurve.obstruction_central
#print axioms DotsCurve.obstruction_preimage
