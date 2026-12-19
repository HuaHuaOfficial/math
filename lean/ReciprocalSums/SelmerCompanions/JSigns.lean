import ReciprocalSums.SelmerCompanions.JTorsion
import ReciprocalSums.SelmerCompanions.JPower

/-!
# Two-torsion cocycles as moving signs

For a square root r of m, the sign of a cocycle at σ is read at the
image σr. This convention makes the twisted multiplication rule explicit.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve Filter
open ReciprocalSums.Selmer (Γ Ω ι sign resGal)
open scoped Classical Topology

section Functor
variable {k L : Type*} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
    {m D r : k} {n U : L}

theorem mark_map (f : k →+* L) (h : f m=n) (g : f D=U) (P : Points m D) :
    mark (root U (f r)) (onPoints f h g P)=mark (root D r) P := by
  cases P with
  | zero => rfl
  | some x y hP =>
    have he : f (root D r)=root U (f r) := by simp [root,g]
    rw [onPoints_some,mark_some,mark_some,←he]
    simp only [f.injective.eq_iff]

variable [CharZero k] (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2=m)

include hm hl hd hr in
theorem marks_trivial (P : Points m D) (hP : P+P=0) (h : mark (root D r) P=1)
    (h' : mark (root D (-r)) P=1) : P=0 := by
  rcases two_cases hm hl hd hr P hP with hP|rfl|rfl|rfl
  · exact hP
  · rw [mark_T₀ hm hl hd (root_ne hd hl hr)] at h
    exact ((show (-1:ℤˣ)≠1 by decide) h).elim
  · rw [mark_T_swap hm hl hd hr] at h'
    exact ((show (-1:ℤˣ)≠1 by decide) h').elim
  rw [mark_T_other hm hl hd hr] at h
  exact ((show (-1:ℤˣ)≠1 by decide) h).elim

end Functor

variable {k L : Type} [Field k] [Field L] {m D : k} {r : Ω k} {f : ZOne m D}

def wt (f : ZOne m D) (r : Ω k) (σ : Γ k) : ℤˣ :=
  mark (root (ι k D) (σ r)) (f.val σ)

theorem double_val (hf : f+f=0) (σ : Γ k) : f.val σ+f.val σ=0 :=
  congrFun (congrArg Subtype.val hf) σ

theorem wt_near_one (f : ZOne m D) (r : Ω k) :
    ∀ᶠ σ : Γ k in 𝓝 1, wt f r σ=1 := by
  filter_upwards [continuous_near_one f] with σ hσ
  rw [wt,hσ,mark_zero]

theorem wt_restrict (e : k →+* L) (f : ZOne m D) (r : Ω k) (σ : Γ L) :
    wt (resZ e m D f) (closureMap e r) σ=wt f r (resGal e σ) := by
  rw [wt,resZ_apply,←over_act]
  exact mark_map (closureMap e) (over_base e m) (over_base e D) _

variable [CharZero k] (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2=ι k m)
include hm hl hd hr

theorem wt_mul (hf : f+f=0) (σ τ : Γ k) :
    wt f r (σ*τ) = wt f (τ r) σ * wt f r τ := by
  have h : (σ (τ r))^2=ι k m := by rw [←map_pow,←map_pow,hr,τ.commutes,σ.commutes]
  have he : act m D σ (f.val τ)+act m D σ (f.val τ)=0 := by
    rw [←act_add,double_val hf,act_zero]
  rw [wt,AlgEquiv.mul_apply,cocycle,
    mark_add (emb_zero hm) (emb_one hl) (emb_zero hd) h _ _ he (double_val hf σ),mul_comm]
  exact congrArg (fun t => wt f (τ r) σ * t)
    (mark_map (r:=τ r) σ.toRingHom (σ.commutes m) (σ.commutes D) (f.val τ))

theorem wt_add {g : ZOne m D} (hf : f+f=0) (hg : g+g=0) (σ : Γ k) :
    wt (f+g) r σ=wt f r σ*wt g r σ := by
  have h : (σ r)^2=ι k m := by rw [←map_pow,hr,σ.commutes]
  exact mark_add (emb_zero hm) (emb_one hl) (emb_zero hd) h
    _ _ (double_val hf σ) (double_val hg σ)

theorem wt_trivial (hf : f+f=0)
    (h : ∀ σ, wt f r σ=1) (h' : ∀ σ, wt f (-r) σ=1) : f=0 := by
  apply Subtype.ext
  funext σ
  have hr' : (σ r)^2=ι k m := by rw [←map_pow,hr,σ.commutes]
  apply marks_trivial (emb_zero hm) (emb_one hl) (emb_zero hd) hr' _ (double_val hf σ) (h σ)
  rw [←map_neg]
  exact h' σ

end ReciprocalSums.SelmerCompanions
