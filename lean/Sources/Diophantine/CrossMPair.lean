import DotsCrossMSpread
import DotsCrossGGood
import DotsCTBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad.Spread
open DotsCT.Spread (twistBlock integrate)
open AstraSelmer DotsCurve AstraResidual G5.AstraFrob AstraRay G5.AstraOnePlace
open AstraTame DotsCurve.Tower PowerSeries Filter DotsCT.Wires
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
section RealPrime
variable {p k d : ℕ} {ε : ℚ} {S : Finset ℕ} {ι : AA ≃ₐ[K] Ω K}
    {θ : K.fixingSubgroup →* G5.AstraOnePlace.Dyadic}

theorem inertia_equation (z : RadicalFrame m₀ m₁) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) [Fact p.Prime] (ho : ¬p∣2)
    (hb : ¬p∣Geometry.bad m₀ m₁) {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {σ τ : Γ K} (hf : ∀ y : ZI, Ideal.Quotient.mk Q ((ρ σ).val • y)=
      (Ideal.Quotient.mk Q y)^p) (hτ : InQ Q (ρ τ).val)
    (c : Strict m₀ m₁ ρ (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d)) v I F a b n)
    (hu : U c=0) :
    wave ρ (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d)) v b n σ (c.val τ)=p • c.val τ := by
  refine DotsCT.TameLift.local_relation he hc ho hf hτ (near c) ?_ (a:=a)
    (fun σ => funext fun i => funext fun j => c.property.1 σ i j)
    _ (c.property.2.2.2.2.2 σ)
  intro g y hg
  have hg' : AtInertia p (ρ g).val := ⟨Q,inferInstance,inferInstance,hg⟩
  have h0 := hθ.2.2.2.1 _ ⟨(ρ g).property,p,Fact.out,ho,hg'⟩
  refine inert c hu ?_ (Geometry.at_odd z hb hg') y
  rw [DotsCT.Artin.project,DotsCT.Tame.dir,MonoidHom.comp_apply,MonoidHom.comp_apply,h0,map_one]
  exact ZMod.val_zero

end RealPrime
end DotsLift.CrossPrime.Triad.Spread
namespace DotsLift.CrossPrime.Triad.Spread
open DotsCT.Spread (twistBlock integrate)
open DotsCurve AstraSelmer PowerSeries G5.AstraTate G5.AstraFrob
open DotsCT.Nine DotsCT.Wing
open scoped Classical

variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ}
    {s v : Γ K → ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

def eval (τ : Γ K) (l : DotsCT.Dual.Char (Geom m₀ m₁)) :
    DotsCT.Dual.Char (Strict m₀ m₁ ρ s v I F a b n) where
  toFun x := l (x.val τ 0 0)
  map_zero' := map_zero l
  map_add' x y := map_add l (x.val τ 0 0) (y.val τ 0 0)

set_option maxHeartbeats 480000 in
theorem relation {σ τ : Γ K} {p : ℕ} {A : Axes (Geom m₀ m₁)}
    {L : Fin 2 → DotsCT.Dual.Char (Geom m₀ m₁)}
    (hL : DotsCT.Transverse.Rule A a L)
    (x : Strict m₀ m₁ ρ s v I F a b n) (hu : U x=0)
    (hf : wave ρ s v b n σ (x.val τ)=p • x.val τ) (i : Fin 2) :
    row (shifts m₀ m₁ ρ s v I F a b n) (fun j => eval τ (L j))
      (twistBlock (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) (ρ σ).val) (s σ) p i) x=0 := by
  refine integrate (p:=p) (q:=s σ) (shifts m₀ m₁ ρ s v I F a b n)
    (fun j => eval τ (L j)) x (fun y => y.val τ 0 0)
    (fun _ _ => rfl) (fun y => y.property.1 τ 0 0) hL
    (matrix_spec A (DotsLift.CrossPrime.Triad.rho m₀ m₁) (ρ σ).val) ?_ i
  change (∑ k ∈ Finset.range (b+1), (s σ).choose k •
      G5.CTSk.act (stable m₀ m₁) (ρ σ).val (((T^k) x).val τ 0 0))=p • x.val τ 0 0
  have h := only_anti x hu σ τ 0 0
  rw [hf,Pi.smul_apply,Pi.smul_apply] at h
  simp only [t_power,Nat.zero_add] at h ⊢
  exact h.symm

end DotsLift.CrossPrime.Triad.Spread
namespace DotsLift.CrossPrime.Triad.Spread
open DotsCT.Spread (twistBlock integrate)
open AstraSelmer DotsCurve G5.AstraFrob G5.AstraOnePlace AstraRay
open DotsCT.First DotsCT.TameLift DotsCT.Wires DotsCT.Nine
open G5.AstraTate
open scoped Classical
variable {K : IntermediateField ℚ AA} {ι : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m₀ m₁ : ℚ} {ε : ℚ} {S : Finset ℕ}
    {θ : K.fixingSubgroup →* G5.AstraOnePlace.Dyadic}
    {a b n k p d N : ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]} {σ τ : Bool → Γ K}
    {v : Γ K → ℕ} {A : Axes (Geom m₀ m₁)} {L : Fin 2 → DotsCT.Dual.Char (Geom m₀ m₁)}

theorem pair_zero (z : RadicalFrame m₀ m₁) (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : DotsCT.Transverse.Rule A a L)
    (x : Strict m₀ m₁ ρ (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d)) v (away ρ (N*p)) F a b n)
    (hu : U x=0)
    (ht : ∀ w j i, i≤b → eval (τ w) (L j) ((T^i) x)=0) :
    ∀ y∈away ρ N, x.val y=0 := by
  refine drop_prime (p:=p) x.val Fact.out x.property.2.2.2.1 ?_
  obtain ⟨_,hdet⟩ := h
  refine hdet (M:=Board m₀ m₁) (a:=a) x.val (near x) ?_ ?_ ?_ ?_
  · intro g y hg
    have h0 := hθ.2.2.2.1 _ ⟨(ρ g).property,p,Fact.out,ho,hg⟩
    refine inert x hu ?_ (Geometry.at_odd z hb hg) y
    rw [DotsCT.Artin.project,DotsCT.Tame.dir,MonoidHom.comp_apply,MonoidHom.comp_apply,h0,map_one]
    exact ZMod.val_zero
  · intro g y hy
    rw [x.property.2.2.2.2.2 g y,hy,map_zero,add_zero]
  · intro g
    exact funext fun i => funext fun j => x.property.1 g i j
  intro w
  funext i j
  by_cases he : j=0
  · subst j
    by_cases hi : i≤b
    · apply hL.detect (x.property.1 _ _ _)
      intro r
      have hw := ht w r i hi
      change L r (((T^i) x).val (τ w) 0 0)=0 at hw
      rwa [t_power,Nat.zero_add] at hw
    exact x.property.2.1 _ _ _ (Or.inl (lt_of_not_ge hi))
  exact narrow x hu _ i j (Nat.pos_of_ne_zero he)


theorem pair_rows (z : RadicalFrame m₀ m₁) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    [Fact p.Prime] (ho : ¬p∣2) (hb : ¬p∣Geometry.bad m₀ m₁)
    (h : Pair p ρ σ τ) (hL : DotsCT.Transverse.Rule A a L)
    (x : Strict m₀ m₁ ρ (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d)) v I F a b n) (hu : U x=0)
    (w : Bool) (i : Fin 2) :
    DotsCT.Wing.row (shifts m₀ m₁ ρ (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d)) v I F a b n)
      (fun j => eval (τ w) (L j))
      (twistBlock (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) (ρ (σ w)).val)
        (DotsCT.Artin.project (DotsCT.Tame.dir ρ θ d) (σ w)) p i) x=0 := by
  obtain ⟨Q,hQ,hcP,ht,hf⟩ := h.1 w
  exact relation hL x hu (inertia_equation z he hc hθ ho hb hf ht.1 x hu) i
end DotsLift.CrossPrime.Triad.Spread

#print axioms DotsLift.CrossPrime.Triad.Spread.inertia_equation
#print axioms DotsLift.CrossPrime.Triad.Spread.relation
#print axioms DotsLift.CrossPrime.Triad.Spread.pair_zero
#print axioms DotsLift.CrossPrime.Triad.Spread.pair_rows
