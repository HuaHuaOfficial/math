import DotsCocycleFlag

/-! At the bottom of the flag, where the original cocycle vanishes,
the obstruction is a constant coboundary even when the chosen
geometric half of zero is not zero. This avoids a hidden normalization
assumption. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {m : ℚ} (hm : m≠0) (hl : m≠1) (f : ZOne m)

theorem half_zero {σ : G} (hσ : σ∈level f 0) :
    halfRep hm hl f σ=halfRep hm hl f 1 := by
  change (2:ℕ)^0 • f.val σ=0 at hσ
  rw [pow_zero,one_smul] at hσ
  exact congrArg (fun P => (geometric_half hm hl P).choose) (hσ.trans (f_one f).symm)

theorem anchor_val {σ τ : G} (hσ : σ∈level f 0) (hτ : τ∈level f 0) :
    (bockstein2 hm hl f σ τ).val=halfRep hm hl f 1 := by
  have hz := halfRep_add hm hl f 1
  rw [f_one] at hz
  dsimp only [bockstein2]
  rw [half_zero hm hl f hσ,half_zero hm hl f hτ,
    half_zero hm hl f ((level f 0).mul_mem hσ hτ),geom_fixed_of_two hm hl _ hz,add_sub_cancel_right]

def projected (a : GeomTwo m →+ Scalar) : Function2 :=
  fun σ τ => a (bockstein2 hm hl f σ τ)

theorem anchor_split (a : GeomTwo m →+ Scalar) :
    SplitOn (level f 0) (projected hm hl f a) := by
  let h1 := (level f 0).one_mem
  let z := projected hm hl f a 1 1
  refine ⟨fun _ => z,fun _ => Eventually.of_forall (fun _ => rfl),?_⟩
  intro σ hσ τ hτ
  have he : bockstein2 hm hl f σ τ=bockstein2 hm hl f 1 1 :=
    Subtype.ext ((anchor_val hm hl f hσ hτ).trans (anchor_val hm hl f h1 h1).symm)
  exact (congrArg a he).trans (add_sub_cancel_right z z).symm

def InFlag (a : GeomTwo m →+ Scalar) (n : ℕ) : Prop :=
  ∀ j < n, StepGate (lead_bit hm hl f j) (projected hm hl f a) ∧
    StepGate (trail_bit hm hl f j) (projected hm hl f a)

theorem climb (a : GeomTwo m →+ Scalar) (hx : cl m f∈Sha m)
    (n : ℕ) (ht : InFlag hm hl f a n) : SplitOn (level f n) (projected hm hl f a) := by
  have hc : CentralTwo (projected hm hl f a) := (obstruction_central hm hl f).post a
  have hv (H : Subgroup G) : AllLocal H (projected hm hl f a) :=
    all_conjugates hc (fun v =>
      (obstruction_local hm hl f v ((all_places _).mp hx v)).post a) H
  induction n with
  | zero => exact anchor_split hm hl f a
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ht n (Nat.lt_succ_self n)
    apply split_step (lead_bit hm hl f n) hc (hv _) h₁
    apply split_step (trail_bit hm hl f n) hc (hv _) h₂
    rw [cut_trail]
    exact ih (fun j hj => ht j (Nat.lt_succ_of_lt hj))

theorem climb_top {n : ℕ} (a : GeomTwo m →+ Scalar) (hx : cl m f∈Sha m)
    (hf : (2:ℕ)^n • f=0) (ht : InFlag hm hl f a n) :
    CentralSplit (projected hm hl f a) := by
  obtain ⟨b,hb,e⟩ := climb hm hl f a hx n ht
  have hall (σ : G) : σ∈level f n := congrFun (congrArg Subtype.val hf) σ
  exact ⟨b,hb,fun σ τ => e σ (hall σ) τ (hall τ)⟩

end DotsCurve.Tower
#print axioms DotsCurve.Tower.anchor_split
#print axioms DotsCurve.Tower.climb
#print axioms DotsCurve.Tower.climb_top
