import ReciprocalSums.PrimeSelection.CrossPDraw
import ReciprocalSums.PrimeSelection.CrossPSetup
import ReciprocalSums.PrimeSelection.CrossPPlace
import ReciprocalSums.DescentCohomology.CTBalance

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ resGal)
open Artin Bank ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Bank (Fresh)
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index)
open ReciprocalSums.DescentCohomology.Centre (frame_separates liftKey)
open scoped Classical
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {J B K:Type} [Fintype J] [Fintype B] [Field K] [CharZero K]
    {a b c n N e r d d₀ w:ℕ} {α β:ℚ}
    {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
    {l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) s v I F a b n)}
    {D:(J→O)→ₗ[O](B→O)}

theorem strict_separates (sm:Packet α β)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow c (D x i)≠0)
    (hp:Complete (K:=K) l) (he:e≤a)
    {x y:J→O} (hr:r+c+(2*N+d+1)≤e)
    (hz:(2:ℕ)^d • portion e (pick (K:=K) l (D (x-y)))∈Walls (α:K) (β:K) v N e) :
    ∀j,PadicInt.toZModPow r (x j)=PadicInt.toZModPow r (y j):=by
  have h₀:=strict_vanish sm F hz (by
    intro σ
    rw [Pi.smul_apply,portion_strict,smul_zero])
  rw [←mul_smul,show (4:ℕ)^N*2^d=2^(2*N+d) by rw [pow_add,pow_mul];rfl] at h₀
  exact frame_separates hD hr (portion_read he (picked hp _) h₀)

def leg (e:ℕ)
    (l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) s v I F a d₀ w))
    (D:(J→O)→ₗ[O](B→O)) (u:J→Index r) : Row (α:K) (β:K) :=
  portion e (pick (K:=K) l (D (liftKey u)))

theorem leg_zero (sm:Packet α β) (e:ℕ)
    (l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) s v I F a d₀ w))
    (D:(J→O)→ₗ[O](B→O)) (u:J→Index r) :
    locate sm F (leg e l D u)=0:=by
  funext σ q
  change Bank.place sm F (portion e (pick (K:=K) l (D (liftKey u))) (resGal F σ) q)=0
  rw [portion_strict,Pi.zero_apply,map_zero]


theorem leg_pledge {s t:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
    {l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) s t I F a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)}
    (hp:Complete (K:=K) l) (hN:N≤w+1) {u:J→Index r}
    (hu:leg e l D u∈lane (α:K) (β:K) N) :
    Pledge I t N e (leg e l D u):=by
  let x:=pick (K:=K) l (D (liftKey u))
  change Pledge I t N e (portion e x)
  refine ⟨⟨fun g _=>⟨hu g,fun j=>?_⟩,portion_loc e x,?_⟩,portion_off e x⟩
  · exact congrFun (congrFun (portion_bound e x) g) j
  intro g _ g' _
  rw [portion_cocycle (picked hp (D (liftKey u))).1 hN hu,add_comm]

end ReciprocalSums.CrossPrime.Triad.Centre
end
