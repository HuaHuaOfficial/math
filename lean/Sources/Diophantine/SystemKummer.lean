import DotsSystemMap
import DotsDenominatorLimit

/-! CP114: actual Kummer classes on a system from a point. Unlike a
formal rank hypothesis this records the cocycle at every exponent. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer AddCommGroup Filter
open scoped Classical Topology
variable {D E : System} {P : D.A} {n : ℕ} {x y : D.Sel}

def Level (D : System) (P : D.A) (n : ℕ) (x : D.Sel) : Prop :=
  ∃ (R : D.A) (f : D.cycles), (2:ℕ)^n • R = P ∧ f.val = D.diff R ∧ D.cls f = x

def Kummer (D : System) (P : D.A) (g : Tate D.Sel) : Prop :=
  ∀ n, D.Level P n (g (dyadicModuleEquiv (denominator n)))

theorem Level.unique (h : D.Level P n x) (h' : D.Level P n y) : x = y := by
  obtain ⟨R,f,hr,hf,rfl⟩ := h
  obtain ⟨S,g,hs,hg,rfl⟩ := h'
  rw [←sub_eq_zero,←map_sub]
  refine (D.cls_zero _).mpr ⟨R-S,mem_primaryComponent.mpr ⟨n,?_⟩,?_⟩
  · rw [smul_sub,hr,hs,sub_self]
  change D.diff (R-S) = f.val-g.val
  rw [hf,hg,map_sub]

theorem Level.lower {k : ℕ} (h : D.Level P (n+k) x) :
    D.Level P n ((2:ℕ)^k • x) := by
  obtain ⟨R,f,hr,hf,rfl⟩ := h
  refine ⟨(2:ℕ)^k • R,(2:ℕ)^k • f,?_,?_,map_nsmul _ _ _⟩
  · rw [←mul_smul,←pow_add,hr]
  change (2:ℕ)^k • f.val = _
  rw [hf,map_nsmul]

theorem Level.push (h : D.Level P n x) (a : Map D E) :
    E.Level (a.f P) n (a.onSel x) := by
  obtain ⟨R,f,hr,hf,rfl⟩ := h
  refine ⟨a.f R,a.push f,by rw [←map_nsmul,hr],?_,rfl⟩
  ext σ
  rw [Map.push_apply,hf]
  change a.f (D.ρ σ R-R) = E.ρ σ (a.f R)-a.f R
  rw [map_sub,a.eq]

theorem level_exists (D : System) (h₂ : ∀ R : D.A, ∃ S, S+S=R)
    (P : D.A) (hp : ∀ σ, D.ρ σ P=P) (n : ℕ) : ∃ x, D.Level P n x := by
  obtain ⟨R,hR⟩ : ∃ R, (2:ℕ)^n • R = P := by
    induction n with
    | zero => exact ⟨P,by rw [pow_zero,one_smul]⟩
    | succ n ih =>
      obtain ⟨X,hX⟩ := ih
      obtain ⟨Y,hY⟩ := h₂ X
      exact ⟨Y,by rw [pow_succ,mul_smul,two_smul,hY,hX]⟩
  have hf : D.diff R ∈ D.cycles := by
    refine ⟨?_,?_,mem_primaryComponent.mpr ⟨n,?_⟩,?_⟩
    · intro σ τ
      change D.ρ (σ*τ) R - R = D.ρ σ (D.ρ τ R-R)+(D.ρ σ R-R)
      rw [D.mul,map_sub];abel
    · filter_upwards [D.stable R] with σ hh
      exact sub_eq_zero.mpr hh
    · rw [← map_nsmul,hR]
      exact funext fun σ => sub_eq_zero.mpr (hp σ)
    intro v
    refine ⟨D.r v R,fun σ => ?_⟩
    change _ = D.r v (D.ρ _ R-R)
    rw [map_sub,D.equiv]
  exact ⟨D.cls ⟨_,hf⟩,R,⟨_,hf⟩,hR,rfl,rfl⟩

theorem kummer_exists (D : System) (h₂ : ∀ R : D.A, ∃ S, S+S=R)
    (P : D.A) (hp : ∀ σ, D.ρ σ P=P) : ∃! g : Tate D.Sel, D.Kummer P g := by
  choose x hx using D.level_exists h₂ P hp
  have hzero : D.Level P 0 0 := by
    refine ⟨P,0,by rw [pow_zero,one_smul],?_,map_zero _⟩
    exact funext fun σ => (sub_eq_zero.mpr (hp σ)).symm
  obtain ⟨g,hg⟩ := lift_compatible x ((hx 0).unique hzero)
    (fun n k => (hx (n+k)).lower.unique (hx n))
  refine ⟨g,fun n => ?_,fun f hf => tate_ext fun n => (hf n).unique ?_⟩ <;>
    rw [hg] <;> exact hx n

theorem Kummer.push {g : Tate D.Sel} (h : D.Kummer P g) (a : Map D E) :
    E.Kummer (a.f P) (a.onSel.comp g) := fun n => (h n).push a

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.Level.unique
#print axioms DotsCurve.Center.System.kummer_exists
#print axioms DotsCurve.Center.System.Kummer.push
