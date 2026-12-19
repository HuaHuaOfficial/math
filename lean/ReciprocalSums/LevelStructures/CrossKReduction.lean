import ReciprocalSums.LevelStructures.CrossKResidue
import ReciprocalSums.LevelStructures.CrossKFrob
import ReciprocalSums.Diophantine.GeometricReduction

/-! Simultaneous reduction, with inertia and the honest Frobenius action
on the same geometric curve. No split-root hypothesis on α is used. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.Selmer (Γ ι)
open ReciprocalSums.EllipticCurves.Good (store inc drop Sp primitive affine_eq lift_entry normalize spec)
open scoped Classical WeierstrassCurve.Projective
variable {k : Type} [Field k] {ρ : ZI →+* k} {u t : k} {X Y : AA}
open ReciprocalSums.EllipticCurves.Good (Inertia rat_place)
open ReciprocalSums.EllipticCurves.TateImage (Residual muBar)
open ReciprocalSums.EllipticCurves.Inert (subfield from_base Specializes)
open G5.CTSk (onPoints)
variable {α β:ℚ} {σ γ:Γ ℚ} {ℓ:ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem Carries.equivariant {P : Geom α β} {Q : Points u t}
    (h : Carries ρ P Q) (g : k →+* k) (hu : g u=u) (ht : g t=t)
    (hg : ∀ a : ZI, ρ (σ • a)=g (ρ a)) :
    Carries ρ (G5.CTSk.act (stable α β) σ P) (onPoints g (model_map g hu ht) Q) := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := h
  choose w hw hw' using fun i => lift_entry ((spec ρ (v i)).transfer g hg)
  have he : inc ρ ∘ w = σ.toRingHom ∘ (inc ρ ∘ v) := funext hw
  have he' : drop ρ ∘ w = g ∘ (drop ρ ∘ v) := funext hw'
  obtain ⟨h₁,h₂⟩ := project_map σ.toRingHom (σ.commutes α) (σ.commutes β) hv
  obtain ⟨h₃,h₄⟩ := project_map g hu ht hr
  refine ⟨w,?_,?_,?_,?_⟩
  · rw [he]; exact h₁
  · rw [he']; exact h₃
  · rw [he]; exact h₂
  · rw [he']; exact h₄


theorem inertia_eq {f : Geom α β →+ Points u t}
    (h : ∀ P, Carries ρ P (f P)) (hg : Inertia ρ σ) (P : Geom α β) :
    f (G5.CTSk.act (stable α β) σ P)=f P := by
  have he : onPoints (RingHom.id k) (model_map (RingHom.id k) (α:=u) (β:=t)
      (A:=u) (B:=t) rfl rfl) (f P)=f P := by
    cases f P <;> rfl
  exact ((h _).unique ((h P).equivariant (RingHom.id k) rfl rfl hg)).trans he

theorem frob_eq {u v:ZMod ℓ} {f : Geom α β →+ Series.Space k u v}
    (h : ∀ P, Carries ρ P (f P)) (hg : Residual ℓ σ ρ) (P : Geom α β) :
    f (G5.CTSk.act (stable α β) σ P)=Series.power k u v (f P) :=
  (h _).unique ((h P).equivariant (frobenius k ℓ) (from_base k u) (from_base k v) hg)

theorem good_fiber (k : Type) [Field k] [CharP k ℓ] {u v:ZMod ℓ} (h : (E u v).Δ≠0) :
    (E (subfield k u) (subfield k v)).Δ≠0 := by
  have he := (map_ne_zero_iff (subfield k (ℓ:=ℓ)) (subfield k (ℓ:=ℓ)).injective).mpr h
  have heq : WeierstrassCurve.map (E u v) (subfield k (ℓ:=ℓ)) =
      E (subfield k u) (subfield k v) := model_map (subfield k (ℓ:=ℓ)) rfl rfl
  rw [← WeierstrassCurve.map_Δ, heq] at he
  exact he

abbrev fiber (α β:ℚ) (ℓ:ℕ) [Fact ℓ.Prime] (k:Type) [Field k] [CharP k ℓ] :=
  Series.Space k (muBar α ℓ) (muBar β ℓ)

structure Reduction (α β:ℚ) (ℓ:ℕ) [Fact ℓ.Prime]
    {k:Type} [Field k] [CharP k ℓ] (ρ:ZI →+* k) (γ:Γ ℚ)
    (f:Geom α β →+ fiber α β ℓ k) : Prop where
  residue : Residual ℓ γ ρ
  carries : ∀ x, Carries ρ x (f x)
  special : Specializes f
  frobenius : ∀ x, f (G5.CTSk.act (stable α β) γ x)=Series.power k (muBar α ℓ) (muBar β ℓ) (f x)
  inertia : ∀ σ, Inertia ρ σ → ∀ x, f (G5.CTSk.act (stable α β) σ x)=f x

theorem reduce (ha:α≠0) (hb:β≠0) (hab:α≠β) (hα:α.den<ℓ) (hβ:β.den<ℓ)
    (h : (E (muBar α ℓ) (muBar β ℓ)).Δ≠0) (hg:Residual ℓ γ ρ) :
    ∃ f:Geom α β →+ fiber α β ℓ k, Reduction α β ℓ ρ γ f := by
  have hx := rat_place ρ hα
  have hy := rat_place ρ hβ
  have he := good_fiber k h
  have hu := (map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr ha
  have hv := (map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hb
  have hw : ι ℚ α≠ι ℚ β := fun h => hab ((ι ℚ).injective h)
  have hc := delta_ne hu hv hw
  obtain ⟨f,hf⟩ := specialization (ℓ:=ℓ) hx hy hc he (halve hu hv hw)
  exact ⟨f,hg,hf,exact_two hx hy hc he hf,frob_eq hf hg,fun _ hi => inertia_eq hf hi⟩

end ReciprocalSums.CrossPrime.Triad
