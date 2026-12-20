import ReciprocalSums.PrimeSelection.CrossPLeg
import ReciprocalSums.DescentCohomology.CTLattice

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ)
open Artin Bank Matrix Filter
open ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.DescentCohomology.Centre (gear gear_fixed gear_sheet pin)
open PowerSeries PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
variable {J K:Type} [Fintype J] [DecidableEq J] [Field K] [CharZero K] {α β:ℚ}
  {s v:ℕ→Γ K→ℕ} {I:ℕ→Set (Γ K)} {F:K→+*k} {a b n:ℕ→ℕ} {V:Filter ℕ}
  {l:∀i:ℕ,J→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) (s i) (v i) (I i) F (a i) (b i) (n i))}
  {B:Matrix J J Sheet} {M:ℕ→Matrix J J Sheet}

theorem gear_pow (h:Tendsto M V (𝓝 B)) (e:ℕ) (u:J→O) (N:ℕ) :
    ∀ᶠ i in V,∀j:J,PadicInt.toZModPow e ((gear (M i)^N*ᵥu) j)=
        PadicInt.toZModPow e ((gear B^N*ᵥu) j) := by
  induction N with
  | zero => exact Eventually.of_forall fun i j => by rw [pow_zero,pow_zero]
  | succ N ih =>
    filter_upwards [ih,gear_fixed h e (gear B^N*ᵥu)] with i hi hfi
    intro j
    rw [pow_succ',pow_succ',←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←hfi]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul] at hi ⊢
    apply Finset.sum_congr rfl
    intro l _
    rw [hi l]

theorem short_draw (ha:Tendsto a V atTop) (hmatrix:Tendsto M V (𝓝 B))
    (hr:∀ᶠ i in V,Detailed (K:=K) l M i) {u:J→O} {N:ℕ} (h0:gear B^N*ᵥu=0) (e:ℕ) :
    ∀ᶠ i in V, Bank.move (α:K) (β:K) N (portion e (pick (K:=K) (l i) u))=0 := by
  filter_upwards [ha.eventually (eventually_ge_atTop e),hr,gear_pow hmatrix e u N] with i hi hc hf
  obtain ⟨hp,A,g,p,hg,hp'⟩:=hc
  have hx:Realizes (K:=K) (l i) (((Artin.U (K:=K) : Module.End ℤ (Cell (α:K) (β:K) (s i) (v i) (I i) F (a i) (b i) (n i)))^N) (pick (K:=K) (l i) u)) (gear (M i)^N*ᵥu):=by
    rw [hp']
    have hm:gear (sheet A g p)=pin A g:=gear_sheet A g p
    rw [hm]
    exact (picked hp u).steps hg N
  have hy:Realizes (K:=K) (l i) 0 (gear B^N*ᵥu):=by
    rw [h0]
    exact ⟨map_zero _,fun j=>by rw [map_zero,Pi.zero_apply,map_zero]⟩
  have eq:=portion_match hi hp.1 hx hy hf
  rw [portion_step,map_zero] at eq
  exact eq

open ReciprocalSums.DescentCohomology.Centre (Key liftKey LinearFace face_limit face_sheet centre_order multiplicity)
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index)
theorem bound_lanes
    (ha:Tendsto a V atTop) (hM:Tendsto M V (𝓝 B))
    (hr:∀ᶠ j in V,Detailed (K:=K) l M j)
    {D:(Key B→O)→ₗ[O](J→O)}
    (hD:∀u,gear B ^ Fintype.card J *ᵥ D u=0)
    (e r b':ℕ) :
    ∀ᶠ j in V,∀u:Key B→Index r,
      leg e (l j) D u∈lane (α:K) (β:K) (Fintype.card J+1+b'):=by
  apply eventually_all.mpr
  intro u
  filter_upwards [short_draw ha hM hr (hD (liftKey u)) e] with j hj
  intro σ t ht
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (show Fintype.card J≤t by omega)
  rw [Nat.add_comm (Fintype.card J) z]
  exact congrFun (congrFun hj σ) z

open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator (up)
theorem det_size [V.NeBot] (hM:Tendsto M V (𝓝 B))
    (hr:∀ᶠ j in V,Detailed (K:=K) l M j) :
    order (up (constantCoeff B.det))=(Fintype.card (Key B):ℕ∞):=by
  have hB:LinearFace B:=by
    apply face_limit hM
    filter_upwards [hr] with j hj
    obtain ⟨_,P,g₀,p₀,_,he⟩:=hj
    rw [he]
    exact face_sheet P g₀ p₀
  simpa only [Key,Fintype.card_fin,ReciprocalSums.DescentCohomology.Centre.multiplicity] using centre_order hB

end ReciprocalSums.CrossPrime.Triad.Centre
end
