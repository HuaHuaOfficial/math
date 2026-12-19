import ReciprocalSums.LevelStructures.CrossKBScalar
import ReciprocalSums.LevelStructures.CrossKBTwin
import ReciprocalSums.PrimeSelection.CrossPPlace
import ReciprocalSums.Descent.LocalOrthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open ReciprocalSums.WeilPairing.Descent (Split Cycle Core dyadic_core)
open ReciprocalSums.WeilPairing (Symbols UnitsAdd push times_nat twistedMap)
open ReciprocalSums.WeilPairing.Clock (Fit Dual headStep turn turn_zero turn_step turn_period turn_add loc_sum)
open Artin (act act_zero act_add act_one)

local notation "k" => ℚ_[2]
variable {α β:ℚ} {n e:ℕ} {t s:Γ k→ℕ} {C D:Row (α:k) (β:k)}
local notation "r₀" => ((β/α:ℚ):k)
variable (pk:Packet α β)

def squash : Row (α:k) (β:k) →+ ReciprocalSums.DescentCohomology.Bank.Row r₀ where
  toFun X σ j:=(Disk.overA pk.disk β).symm (X σ j)
  map_zero':=by funext σ j;exact map_zero _
  map_add' _ _:=by funext σ j;exact map_add _ _ _

lemma under_action (g:Γ k) (x:Geom (α:k) (β:k)) :
    (Disk.overA pk.disk β).symm (act (α:k) (β:k) g x)=
      ReciprocalSums.Selmer.act r₀ g ((Disk.overA pk.disk β).symm x) := by
  apply (Disk.overA pk.disk β).injective
  simp only [←Disk.act_turn,AddEquiv.apply_symm_apply]

lemma squash_skew (t:Γ k→ℕ) (n:ℕ) (g:Γ k) (x:ℕ→Geom (α:k) (β:k)) (j:ℕ) :
    (Disk.overA pk.disk β).symm (skew (α:k) (β:k) t n g x j)=
      ReciprocalSums.DescentCohomology.Bank.skew r₀ t n g (fun i=>(Disk.overA pk.disk β).symm (x i)) j := by
  simp only [skew_apply,ReciprocalSums.DescentCohomology.Bank.skew_apply,map_sum,map_nsmul,under_action pk]

theorem squash_ready (h:Ready ⊤ t n e C) :
    ReciprocalSums.WeilPairing.Clock.Ready ⊤ t n e (squash pk C) := by
  let i:=(Disk.overA pk.disk β).symm
  refine ⟨fun g hg=>⟨fun j hj=>?_,fun j=>?_⟩,fun j g=>?_,fun g hg f hf=>?_⟩
  · exact (congrArg i ((h.support g hg).tail j hj)).trans (map_zero i)
  · exact (map_nsmul i _ _).symm.trans ((congrArg i ((h.support g hg).kill j)).trans (map_zero i))
  · exact (h.loc j g).mono fun _ he=>congrArg i he
  funext j
  change i (C (g*f) j)=_
  rw [h.law g hg f hf,Pi.add_apply,map_add]
  exact congrArg (·+i (C g j)) (squash_skew pk t n g (C f) j)

theorem unsquash_wall (h:squash pk C ∈ ReciprocalSums.DescentCohomology.Bank.Walls r₀ t n e) :
    C ∈ Walls (α:k) (β:k) t n e := by
  obtain ⟨x,hx,he,h⟩:=h
  let i:=Disk.overA pk.disk β
  refine ⟨fun j=>i (x j),fun j hj=>?_,fun j=>?_,?_⟩
  · exact (congrArg i (hx _ hj)).trans (map_zero i)
  · exact (map_nsmul i _ _).symm.trans ((congrArg i (he _)).trans (map_zero i))
  funext g j
  apply i.symm.injective
  refine Eq.trans ?_ (congrFun (congrFun h g) j)
  simp only [i,edge_apply,Pi.sub_apply,map_sub,ReciprocalSums.DescentCohomology.Bank.edge_apply,
    squash_skew pk,AddEquiv.symm_apply_apply]

variable {hα:(α:k)≠0} {hm:(β:k)≠0} {hl:(α:k)≠(β:k)}

theorem squash_against (h₀:r₀≠0) (h₁:r₀≠1) (hx:Ready ⊤ t n e C)
    (hy:Ready ⊤ s n e D) (h:Against hα hm hl s n e D C) :
    ReciprocalSums.DescentCohomology.Bank.FiniteRow.Against h₀ h₁ s n e (squash pk D) (squash pk C) := by
  obtain ⟨a,ha⟩:=uniform_scalar hα hm hl h₀ h₁ e (Disk.overA pk.disk β).symm
  intro b
  have v:ReciprocalSums.WeilPairing.Clock.mix h₀ h₁ s n e (ReciprocalSums.DescentCohomology.Bank.move r₀ b (squash pk C)) (squash pk D)=
      fun g f=>mix hα hm hl s n e (move (α:k) (β:k) b C) D g f ^ a := by
    funext g f
    rw [ReciprocalSums.WeilPairing.Clock.mix_prod,mix_prod,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    have hp : (2:ℕ)^e • move (α:k) (β:k) b C g j=0 := (hx.support g trivial).kill (j+b)
    have hq:=(fit_skewed (hy.support f trivial) s g).kill (n-1-j)
    have hv:=(ha _ _ hp hq).symm
    rw [squash_skew pk] at hv
    exact hv
  rw [v]
  exact ReciprocalSums.DescentCohomology.Bank.FiniteRow.test_power (h b) a


end ReciprocalSums.CrossPrime.Triad.Bank
end
