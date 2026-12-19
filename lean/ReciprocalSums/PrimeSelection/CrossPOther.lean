import ReciprocalSums.PrimeSelection.CrossPDefect
import ReciprocalSums.PrimeSelection.CrossPPrize
import ReciprocalSums.SimultaneousPrimes.CrossFree

/-! All places except the prescribed one. Small finite places use the
local Kummer images. At large odd primes the estimate uses only the
actual inertia in the chosen branch. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer hiding boundary
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.FixedOdd Filter
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {a c:Mark} {h:Γ ℚ→Scalar} {χ:Quad ℚ} {φ:UnitPlane} {T ℓ:ℕ}

def SmallSplit (ℓ:ℕ) (φ:UnitPlane) : Prop :=
  ∀(p:ℕ)[Fact p.Prime], IsSquare (-(ℓ:ℚ_[p])) → ∀t:Γ ℚ,
    Split ⊤ 4 (Compass.localValue (site p) t φ)

def QuietAt (T ℓ:ℕ) (χ:Quad ℚ) (φ:UnitPlane) : Prop :=
  ∀(p:ℕ)[Fact p.Prime], T<p → p≠ℓ → ∀(t:Γ ℚ) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p],
    ∀i, Branch p t Q i → ∀g, InQ Q (atVertex p t g) →
      bits χ (atVertex p t g)=0 ∧ ∀j:Γ ℚ, φ (atVertex p t g) j=1 ∧ φ j (atVertex p t g)=1

theorem cycle_local {n:ℕ} (hc:Cycle ⊤ n φ) (v:Site) (a:Γ ℚ) :
    Cycle ⊤ n (Compass.localValue v a φ) := by
  let f:=twistedRes v a
  let e:=Units.map (twistedMap v a).toMonoidHom
  have mf (g:Γ (atSite v)) (x:(Ω ℚ)ˣ) :
      e (actU (f g) x)=actU g (e x):=Units.ext (twisted_scalar v a g x.val)
  refine ⟨?_,fun g _ j _ => ⟨?_,fun k _ => ?_⟩⟩
  · have he : Continuous (fun p:Γ (atSite v) × Γ (atSite v) => (f p.1,f p.2)) :=
      (f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)
    exact fun p => (hc.1.pre he p).mono fun _ h₁ => congrArg e h₁
  · change e (φ (f g) (f j))^n=1
    rw [←map_pow,(hc.2 _ (by simp) _ (by simp)).1,map_one]
  change e (φ (f g) (f j))*e (φ (f (g*j)) (f k))=
    actU g (e (φ (f j) (f k))) * e (φ (f g) (f (j*k)))
  rw [map_mul f,map_mul f,←map_mul e,(hc.2 _ (by simp) _ (by simp)).2 _ (by simp),
    map_mul e,mf]

theorem split_identity {F:Type} [Field F] [CharZero F] {L:Subgroup (Γ F)}
    {n:ℕ} {u:Γ F→Γ F→(Ω F)ˣ} (h:∀g∈L,∀j∈L,u g j=1) : Split L n u := by
  refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,
    fun g hg => ⟨one_pow _,fun j hj => ?_⟩⟩
  rw [h g hg j hj,boundary,map_one,mul_one,div_one]

variable [Fact ℓ.Prime]

theorem Defect.other (H:Defect χ a c φ) (hc:Prize a c h T ℓ)
    (hd:Cuts (-(ℓ:ℚ)) χ) (ht:2≤T) (hs:SmallSplit ℓ φ) (hq:QuietAt T ℓ χ φ) :
    ∀ v, v≠site ℓ → ∀t, Split ⊤ 4 (Compass.localValue v t (correct χ h φ)) := by
  rintro (_|⟨p,hp⟩) hv t
  · rw [H.local_formula h t (hc.posa.real_zero t) (hc.posc.real_zero t)]
    refine split_identity (fun g _ j _ => ?_)
    rw [hc.real t j,mul_zero]
    simp [ReciprocalSums.WeilPairing.Descent.encode]
  have : Fact p.Prime := ⟨hp⟩
  have hne:p≠ℓ := by intro e;subst p;exact hv rfl
  change Split ⊤ 4 (Compass.localValue (site p) t (correct χ h φ))
  rcases hc.good p with ho|⟨hpt,hi⟩
  · have hr : IsSquare (placeMap (site p) (-(ℓ:ℚ))) := by
      rw [map_neg,map_natCast]
      exact ho
    rw [correct_zero (zero_at hd hr t)]
    exact hs p ho t
  apply free_at_prime p (by omega) t (e:=2) (cycle_local (H.cycle hc.law) (site p) t)
  intro Q hQ hu i hi' g hg j
  obtain ⟨hz,hf⟩ := hq p hpt hne t Q i hi' g hg
  have hg₀ : h (atVertex p t g)=0 := (hi _ ⟨Q,hQ,hu,hg⟩).1
  let e:=Units.map (twistedMap (site p) t).toMonoidHom
  change e (correct χ h φ (atVertex p t g) (atVertex p t j))=1 ∧
    e (correct χ h φ (atVertex p t j) (atVertex p t g))=1
  obtain ⟨hl,hr⟩ := hf (atVertex p t j)
  simp only [correct,hl,hr,hz,hg₀,zero_mul,mul_zero,ReciprocalSums.WeilPairing.Descent.encode,ite_true,
    one_mul,map_one,and_self]

end ReciprocalSums.CrossPrime.Govern
