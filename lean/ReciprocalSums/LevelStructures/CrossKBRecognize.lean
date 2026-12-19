import ReciprocalSums.LevelStructures.CrossKBLabel
import ReciprocalSums.DescentConditions.CrossDAugment

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.WeilPairing.Descent (Split)
open Finset Filter
open scoped Classical Topology

section
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {e h n:ℕ} {t s:G→*Multiplicative (Index h)} {x y:Row (m:k)}
theorem Core.orthogonal (hm:(m:k)≠0) (hl:(m:k)≠1) (hh:e+(n+1)≤h)
    (ht:IsLocallyConstant t) (hs:IsLocallyConstant s)
    (ho:∀g,(t g).toAdd+(s g).toAdd=0)
    (hx:x∈Core m (clock t) h (n+1) e) (hy:y∈Core m (clock s) h (n+1) e) :
    Split ⊤ (2^e) (mix hm hl (clock s) (n+1) e x y):=by
  obtain ⟨P,hP,rfl⟩:=hx
  obtain ⟨Q,hQ,rfl⟩:=hy
  refine mix_paint hm hl hh _ _ (clock_loc ht) (clock_loc hs) (clock_sum t) (clock_sum s) ?_ hP.1 hQ.1
  intro g
  simpa only [clock,ZMod.natCast_zmod_val] using ho g


end
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {J n e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {C D:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)

theorem Core.ready (hh:e+n≤h) (ht:IsLocallyConstant t) (hy:C∈Core m (clock t) h n e) :
    Ready ⊤ (clock t) n e C:=by
  obtain ⟨P,hp,rfl⟩:=hy
  exact ready_paint hh (clock_loc ht) (clock_sum t) hp.1

theorem Core.tests (hh:e+(n+1)≤h) (ht:IsLocallyConstant t) (hu:IsLocallyConstant u)
    (ho:∀g,(t g).toAdd+(u g).toAdd=0)
    (hx:C∈Core m (clock t) h (n+1) e) (hy:D∈Core m (clock u) h (n+1) e) :
    Against hm hl (clock u) (n+1) e D C:=
  fun b=>Core.orthogonal hm hl hh ht hu ho (Core.step hx hh b) hy

/-- The only required lower bound is on the top entry of the test row.
After clearing it, the next obstruction is represented by a strictly
shorter row. Charge at most 2^(j+7) per occupied coefficient. -/
theorem Core.recognize (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hc:Ready ⊤ (clock t) (n+1) e C) (hd:D∈Core m (clock u) h (n+1) e)
    (hx:Against hm hl (clock u) (n+1) e D C)
    (h4:Stiff (m:k)) {L:Points (m:k)→+k} (hL:Matches L)
    {U:Points (m:k)} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom (m:k)} (he:((2:ℕ)^e) • P=base (m:k) U)
    (hP:∀g,D g n=act (m:k) g P-P)
    (b:ℕ) (hb:b≤n+1) (hc':∀σ i,b ≤ i→C σ i=0) :
    (2:ℕ)^((j+7)*b) • C∈Core m (clock t) h (n+1) e:=by
  have hD:=Core.ready hh hu hd
  induction b generalizing C with
  | zero =>
    rw [show C=0 from funext fun σ=>funext fun i=>hc' σ i (by omega),smul_zero]
    exact AddSubgroup.zero_mem _
  | succ b ih =>
    obtain ⟨R,hR⟩:=node_single hm hl (moved_ready hc b) hD
      (fun σ i hi _=>hc' σ (i+b) (by omega)) (hx b) h4 hL hj he hP
    have hq:∀σ,act (m:k) σ ((2:ℕ)^e • R)=(2:ℕ)^e • R:=by
      intro σ
      change actHom (m:k) σ _=_
      rw [map_nsmul,←sub_eq_zero,←smul_sub,
        show actHom (m:k) σ R-R=(2:ℕ)^(j+3) • move (m:k) b C σ 0 from (hR σ).symm,
        smul_comm,((moved_ready hc b).support σ trivial).kill,smul_zero]
    obtain ⟨Q,hQ⟩:=(act_fixed _).mp hq
    obtain ⟨Y,hY,hY'⟩:=Core.lift_head s hg ht hi hZ b hQ.symm
    have H:=Core.mono m (clock t) hb hh hY
    let p:ℕ:=2^(j+7)
    have hz:∀σ i,b ≤ i→(p • C-Y) σ i=0:=by
      intro σ i hi'
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
      rcases hi'.eq_or_lt with he'|h'
      · subst i
        rw [hY',←hR,show move (m:k) b C σ 0=C σ b by
            change C σ (0+b)=_;rw [zero_add],←mul_smul,
            show 16*(2:ℕ)^(j+3)=p from by unfold p;rw [show j+7=4+(j+3) by omega,pow_add (2:ℕ) 4 (j+3)] <;> rfl,
            sub_self]
      rw [hc' σ _ h',smul_zero,Core.tail hY σ i h',sub_zero]
    have HY:=Core.ready hh ht H
    have Hx:=minus_test hm hl (scaled_ready hc p) HY hD (scaled_test hm hl hc hD hx p)
      (Core.tests hm hl hh ht hu ho H hd)
    have hq':=ih (minus_ready (scaled_ready hc p) HY) Hx (by omega) hz
    rw [smul_sub] at hq'
    rw [Nat.mul_succ,pow_add,mul_smul]
    have finish:=(Core _ _ _ _ _).add_mem hq'
      ((Core _ _ _ _ _).nsmul_mem H ((2:ℕ)^((j+7)*b)))
    rw [sub_add_cancel] at finish
    exact finish


end ReciprocalSums.CrossDyad.Node
end
