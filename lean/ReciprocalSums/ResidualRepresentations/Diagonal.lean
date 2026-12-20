import ReciprocalSums.ResidualRepresentations.Action
import ReciprocalSums.ResidualRepresentations.Map

/-!
# Geometric coboundaries and the strict complex

The coefficient action is the identity at every imposed inertia element.
All global coboundaries therefore give genuine strict cocycles.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι cuts_exists)
open ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {P : Γ K → PS} {n : ℕ}
  {F : K →+* ℚ_[2]} {I : Set (Γ K)}

theorem turn_sub (P : Γ K → PS) (σ : Γ K) (v w : Vector m D) (i : ℕ) :
    turn P σ (v-w) i=turn P σ v i-turn P σ w i := by
  have hn : -w=w := funext fun _ => vector_self _
  rw [sub_eq_add_neg,hn,turn_add,sub_eq_add_neg,vector_self]

theorem diagonal [CharZero K] (hm : m≠0) (hl : m≠1) (hd : D≠0) (hp : ActTo n P)
    (hi : ∀ τ ∈ I, ∀ v : Vector m D, turn P τ v=v) (b : Vector m D) :
    (boundary P b,b)∈cycles m D P I F n := by
  refine ⟨fun i h => ⟨?_,?_⟩,?_,fun _ _ _ => rfl⟩
  · intro σ
    filter_upwards [turn_loc hp b i h σ] with τ ht
    exact congrArg (·-b i) ht
  · intro σ τ
    change turn P (σ*τ) b i-b i=turn P σ b i-b i+turn P σ (turn P τ b-b) i
    rw [turn_sub,turn_mul hm hl hd hp σ τ b i h]
    abel
  intro τ hτ i _
  change turn P τ b i-b i=0
  rw [hi τ hτ,sub_self]

variable {L : IntermediateField ℚ AA} {u : ℚ} {r : ℕ} {E : L}
    {w : AA ≃ₐ[L] Ω L} {ρ : Γ L →* L.fixingSubgroup} {S : Finset ℕ}
    {a : L.fixingSubgroup} {ψ : L.fixingSubgroup →* Digit n}

theorem off_fixed (hm : 0<u) (hl : u<1) (he : Intertwines w ρ)
    (hs : divisors (u.den*u.num.natAbs) ⊆ S) (hψ : Signed r a ψ) (hE : E≠0)
    (τ : Γ L) (ht : τ∈outside ρ r S) (v : Vector (u:L) E) :
    turn (series (ψ.comp ρ)) τ v=v := by
  have hm' : (u:L)≠0 := by exact_mod_cast hm.ne'
  have hl' : (u:L)≠1 := by exact_mod_cast hl.ne
  obtain ⟨κ,hκ⟩ := cuts_exists hm'
  let t := hκ.choose
  have hr : t^2=ι L (u:L) := hκ.choose_spec.2.1
  have hv := outside_trivial hm he hs hκ τ ht
  have hP : (ψ.comp ρ) τ=1 := by
    apply hψ.2.2.1
    obtain ⟨Q,hQ,hn,h⟩ := ht.1
    exact ⟨Q,hQ,fun hh => hn (Q.mul_mem_left _ hh),h⟩
  apply turn_fixed hm' hl' hE (series_one hP)
  intro x
  apply frame_injective hm' hl' hE hr
  rw [frame_move hm' hl' hE hr hκ,hv,zero_mul,add_zero]

end ReciprocalSums.ResidualRepresentations
