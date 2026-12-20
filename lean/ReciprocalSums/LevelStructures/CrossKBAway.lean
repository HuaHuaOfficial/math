import ReciprocalSums.LevelStructures.CrossKBCharge
import ReciprocalSums.WeilPairing.Away
import ReciprocalSums.Descent.LocalSpin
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

open ReciprocalSums.EllipticCurves.Center (cutGroup cut_open)
open ReciprocalSums.EllipticCurves (place_ne_zero)
open ReciprocalSums.DescentCohomology.Tame (atVertex vertex)
open ReciprocalSums.Frobenius (AtInertia)
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad site)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass (OddZero one_branch localValue onto)

open ReciprocalSums.WeilPairing.Unramified (away_odd)
theorem mix_flat {K:Type} [Field K] [CharZero K] {α β:K} (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (s:Γ K→ℕ) (n e:ℕ) (C D:Row α β) {g:Γ K} (hg:C g=0) (hf:D g=0) (f:Γ K) :
    mix hα hm hl s n e C D g f=1 ∧ mix hα hm hl s n e C D f g=1:=by
  constructor
  · rw [mix_prod,hg]
    refine prod_eq_one fun i _=>?_
    rw [Pi.zero_apply,pairing_flip,pairing,Symbols.at_null]
    change (1:(Ω K)ˣ)⁻¹=1
    exact inv_one
  rw [mix_prod,hf,map_zero]
  refine prod_eq_one fun i _=>?_
  rw [Pi.zero_apply,pairing,Symbols.at_null]
  rfl

theorem local_rows (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p]))) (a:GI)
    {α β:ℚ_[p]} (hα:α≠0) (hm:β≠0) (hl:α≠β) {t s:Γ ℚ_[p]→ℕ} {n e:ℕ}
    {C D:Row α β}
    (hs:Dual U t s n e) (hc:Ready U t n e C) (hd:Ready U s n e D)
    (hz:∀g∈U,AtInertia p (atVertex p a g)→ C g=0 ∧ D g=0) :
    Split U (2^e) (mix hα hm hl s n e C D):=by
  refine away_odd p ho U ou a (mix_cycle hα hm hl hs hc hd) ?_
  intro g hg h f _
  exact mix_flat hα hm hl s n e C D (hz g hg h).1 (hz g hg h).2 f

theorem global_rows (p:ℕ) [Fact p.Prime] (ho:p≠2)
    {H:Subgroup (Γ ℚ)} (oh:IsOpen (H:Set (Γ ℚ))) (a:GI)
    {α β:ℚ} (hα:placeMap (vertex p) α≠0) (hm:placeMap (vertex p) β≠0) (hl:placeMap (vertex p) α ≠ placeMap (vertex p) β)
    {t s:(Γ ℚ)→ℕ} {n e:ℕ} {C D:Row α β}
    (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D)
    (hz:∀g∈H,AtInertia p g→ C g=0 ∧ D g=0) :
    Split (H.comap (twistedRes (vertex p) a).toMonoidHom) (2^e)
      (mix hα hm hl (s ∘ twistedRes (vertex p) a) n e (pass (vertex p) a C) (pass (vertex p) a D)):=by
  let U:Subgroup (Γ ℚ_[p]):=H.comap (atVertex p a).toMonoidHom
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p a).continuous
  refine local_rows p ho U ou a hα hm hl (hs.at_place (vertex p) a)
    (hc.at_place (vertex p) a) (hd.at_place (vertex p) a) ?_
  intro g hg he
  have hz' (x:Row α β) (hx:x (twistedRes (vertex p) a g)=0) : pass (vertex p) a x g=0:=by
    funext j
    change Triad.place α β (vertex p) a (x (twistedRes (vertex p) a g) j)=0
    rw [hx,Pi.zero_apply,map_zero]
  exact ⟨hz' _ (hz (atVertex p a g) hg he).1,hz' _ (hz (atVertex p a g) hg he).2⟩

section
variable {χ:Quad ℚ} {α β:ℚ}
theorem pass_scale (v:Site) (a:Γ ℚ) (D:Row α β) (d:ℕ) :
    pass v a (d • D)=d • pass v a D:=by
  funext g j
  change Triad.place α β v a (d • D (twistedRes v a g) j)=
    d • Triad.place α β v a (D (twistedRes v a g) j)
  rw [map_nsmul]


variable {n e b c:ℕ} {t u:Γ ℚ→ℕ} {C D:Row α β}
theorem paid_at (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (q:ℕ) [Fact q.Prime] (ho:q≠2) (a:Γ ℚ)
    (ht:Dual (cutGroup χ) t u n e) (hc:Ready (cutGroup χ) t n e C)
    (hd:Ready (cutGroup χ) u n e D)
    (hh:Nat.card (Fixed (α:ℚ_[q]) (β:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c)
    (hb:n*c^2≤b) :
    Split ((cutGroup χ).comap (twistedRes (vertex q) a).toMonoidHom) (2^e)

      (mix (place_ne_zero (vertex q) hα) (place_ne_zero (vertex q) hm)
        ((placeMap (vertex q)).injective.ne hl)
        (u ∘ twistedRes (vertex q) a) n e (pass (vertex q) a C) (pass (vertex q) a (((2:ℕ)^b) • D))):=by
  let H:Subgroup (Γ ℚ_[q]):=(cutGroup χ).comap (atVertex q a).toMonoidHom
  have oh:IsOpen (H:Set (Γ ℚ_[q])):=(cut_open χ).preimage (atVertex q a).continuous

  have hq:=open_price q ho oh (place_ne_zero (vertex q) hα)
    (place_ne_zero (vertex q) hm) ((placeMap (vertex q)).injective.ne hl) hh
  rw [pass_scale]
  exact charge_cup (place_ne_zero (vertex q) hα) (place_ne_zero (vertex q) hm)
    ((placeMap (vertex q)).injective.ne hl) (ht.at_place (vertex q) a)
    (hc.at_place (vertex q) a) (hd.at_place (vertex q) a) hq hb
end

end ReciprocalSums.CrossPrime.Triad.Bank
end
