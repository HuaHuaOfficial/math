import ReciprocalSums.PrimeSelection.CrossPSettle
import ReciprocalSums.DescentCohomology.CTBalance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ resGal Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index)
open ReciprocalSums.CrossDyad.Node (Core)
open scoped Classical
local notation "k" => ℚ_[2]
variable {K:Type} [Field K] {n b e r:ℕ}

def blades (a d:K) (u:Fin n→Index r) : Row a d→+Row a d where
  toFun x:=∑i:Fin n,(u i).val • move a d i.val x
  map_zero':=by simp
  map_add' x y:=by simp only [map_add,smul_add,Finset.sum_add_distrib]

theorem blades_at (a d:K) (u:Fin n→Index r) (x:Row a d) (σ:Γ K) (j:ℕ) :
    blades a d u x σ j=∑i:Fin n,(u i).val • x σ (j+i.val):=by
  change (∑i:Fin n,(u i).val • move a d i.val x) σ j=_
  simp only [Finset.sum_apply,Pi.smul_apply]
  rfl

theorem blades_local {α β:ℚ} (pk:Packet α β) (F:K→+*k)
    (u:Fin n→Index r) (x:Row (α:K) (β:K)) :
    locate pk F (blades (α:K) (β:K) u x)=ReciprocalSums.DescentCohomology.Bank.blades ((β/α:ℚ):k) u (locate pk F x):=by
  funext σ j
  change place pk F (blades (α:K) (β:K) u x (resGal F σ) j)=_
  rw [blades_at,map_sum,ReciprocalSums.DescentCohomology.Bank.blades_at]
  exact Finset.sum_congr rfl (fun _ _=>map_nsmul _ _ _)

variable [CharZero K] {m d:K} {I:Set (Γ K)} {t:Γ K→ℕ} {x:Row m d}
lemma Pledge.blade (hx:Pledge I t n e x) (u:Fin b→Index r) :
    Pledge I t n e (blades m d u x):=by
  change Pledge I t n e (∑i:Fin b,(u i).val • move m d i.val x)
  generalize (Finset.univ:Finset (Fin b))=S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa only [zero_smul] using hx.scale 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hx.step i.val).scale (u i).val).add ih

lemma native_blades {m:ℚ} {t:Γ k→ℕ} {h:ℕ} {x:ReciprocalSums.DescentCohomology.Bank.Row (m:k)}
    (hx:x∈Core m t h n e) (hh:e+n≤h) (u:Fin b→Index r) :
    ReciprocalSums.DescentCohomology.Bank.blades (m:k) u x∈Core m t h n e:=by
  change (∑i:Fin b,(u i).val • ReciprocalSums.DescentCohomology.Bank.move (m:k) i.val x)∈Core m t h n e
  exact AddSubgroup.sum_mem _ (fun i _=>AddSubgroup.nsmul_mem _ (Core.step hx hh i.val) _)


lemma Settled.blade {α β:ℚ} {pk:Packet α β} {χ:Quad ℚ} {S:Finset ℕ} {p h:ℕ}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {T:Γ (cutField χ)→ℕ} {X:Row (α:cutField χ) (β:cutField χ)}
    (hx:Settled pk ρ p S T F F' h n e X) (hh:e+n≤h) (u:Fin b→Index r) :
    Settled pk ρ p S T F F' h n e (blades (α:cutField χ) (β:cutField χ) u X):=
  ⟨hx.hold.blade u,by rw [blades_local];exact native_blades hx.left hh u,
    by rw [blades_local];exact native_blades hx.right hh u⟩


end ReciprocalSums.CrossPrime.Triad.Bank
end
