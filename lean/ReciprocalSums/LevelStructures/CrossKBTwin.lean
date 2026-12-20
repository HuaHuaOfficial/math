import ReciprocalSums.LevelStructures.CrossKBAway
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

variable {χ:Quad ℚ} {d α β:ℚ} {n e:ℕ} {a b:(Γ ℚ)}
variable {C D:Row α β} {s t:(Γ ℚ)→ℕ}
section
variable (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem at_mix (v:Site) (a:(Γ ℚ)) (ha:placeMap v α≠0) (ht:placeMap v β≠0) (hu:placeMap v α ≠ placeMap v β)
    (s:(Γ ℚ)→ℕ) (n e:ℕ) (C D:Row α β) :
    localValue v a (mix hα hm hl s n e C D)=
      mix ha ht hu (s ∘ twistedRes v a) n e (pass v a C) (pass v a D):=
  funext fun g=>funext fun f=>mix_twisted hα hm hl v a ha ht hu s n e C D g f

theorem twin_test (hd:d<0) (hχ:Cuts d χ)
    (ht:∀σ,twistedRes dyad b σ∈cutGroup χ) (hn:χ a≠χ b)
    (hs:Dual (cutGroup χ) t s n e)
    (hC:Ready (cutGroup χ) t n e C) (hD:Ready (cutGroup χ) s n e D)
    (ho:OddZero χ (2^e) (mix hα hm hl s n e C D))
    (hw:pass dyad b C∈Walls (placeMap dyad α) (placeMap dyad β) (t ∘ twistedRes dyad b) n e) :
    Split ⊤ (2^e) (mix (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl)
      (s ∘ twistedRes dyad a) n e (pass dyad a C) (pass dyad a D)):=by
  have hcl:=(cutGroup χ).isClosed_of_isOpen (ReciprocalSums.EllipticCurves.Center.cut_open χ)
  rw [←at_mix hα hm hl]
  apply one_branch hd hχ ht hn (mix_cycle hα hm hl hs hC hD) (mix_core hα hm hl hcl hD C) ho
  rw [at_mix hα hm hl dyad b (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl),←onto ht]
  obtain ⟨x,hx,he,hxe⟩:=hw
  exact wall_left _ _ _ (hs.at_place dyad b) (hD.at_place dyad b) ⟨hx,he⟩
    (fun g _=>(congrFun hxe g).symm)

end
variable {c ℓ:ℕ} {S:Finset ℕ} {H:Subgroup (Γ ℚ)} {r:ℕ}
theorem moved (hc:Ready H t n e C) (j:ℕ) :
    Ready H t n e (move α β j C):=by
  refine ⟨fun g hg=>⟨fun i hi=>(hc.support g hg).tail (i+j) (by omega),
    fun i=>(hc.support g hg).kill (i+j)⟩,fun i=>hc.loc (i+j),?_⟩
  intro g hg f hf
  funext i
  change C (g*f) (i+j)=skew α β t n g (fun l=>C f (l+j)) i+C g (i+j)
  rw [hc.law g hg f hf,Pi.add_apply]
  simp only [skew_apply,add_right_comm i j]

def Unpriced (χ:Quad ℚ) (S:Finset ℕ) (r:ℕ) (C D:Row α β) : Prop :=
  ∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→q≠r→∀g∈cutGroup χ,
    AtInertia q g→C g=0 ∧ D g=0

theorem Unpriced.shift (hz:Unpriced χ S r C D) (j:ℕ) :
    Unpriced χ S r (move α β j C) D:=by
  intro q hq ho hS hr g hg hi
  obtain ⟨u,v⟩:=hz q ho hS hr g hg hi
  exact ⟨funext fun i=>congrFun u (i+j),v⟩

def Covers (χ:Quad ℚ) (S:Finset ℕ) (r c:ℕ) (α β:ℚ) (hα:α≠0) (hm:β≠0) (hl:α≠β) : Prop :=
  ∀{n e ℓ:ℕ} {t s:(Γ ℚ)→ℕ} {C D:Row α β}, Dual (cutGroup χ) t s n e →
    Ready (cutGroup χ) t n e C → Ready (cutGroup χ) s n e D →
    Unpriced χ S r C D → n*c^2≤ℓ →
    OddZero χ (2^e) (mix hα hm hl s n e C (((2:ℕ)^ℓ) • D))


theorem of_prices (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (h:∀q:ℕ,∀[Fact q.Prime],q≠2→q∈insert r S→∀a:(Γ ℚ),∀e:ℕ,
      Nat.card (Fixed (α:ℚ_[q]) (β:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c) :
    Covers χ S r c α β hα hm hl:=by
  intro n e ℓ t s C D ht hC hD hz hℓ q hq ho z
  rw [at_mix hα hm hl (site q) z (place_ne_zero (site q) hα) (place_ne_zero (site q) hm)
    ((placeMap (site q)).injective.ne hl)]
  by_cases hq':q∈insert r S
  · exact paid_at hα hm hl q ho z ht hC hD (h q ho hq' z e) hℓ
  have hn:q≠r ∧ q∉S:=by simpa using hq'
  apply global_rows q ho (cut_open χ) z (place_ne_zero (site q) hα)
    (place_ne_zero (site q) hm) ((placeMap (site q)).injective.ne hl) ht hC (hD.scale ((2:ℕ)^ℓ))
  intro g hg hI
  obtain ⟨u,v⟩:=hz q ho hn.2 hn.1 g hg hI
  exact ⟨u,by rw [Pi.smul_apply,v,nsmul_zero]⟩

def Against {K:Type} [Field K] [CharZero K] {A B:K}
    (hA:A≠0) (hB:B≠0) (hAB:A≠B) (s:Γ K→ℕ) (n e:ℕ) (D C:Row A B) : Prop :=
  ∀ b:ℕ,Split ⊤ (2^e) (mix hA hB hAB s n e (move A B b C) D)

variable {hα:α≠0} {hm:β≠0} {hl:α≠β}
lemma pass_moved (v:Site) (a:(Γ ℚ)) (C:Row α β) (j:ℕ) :
    pass v a (move α β j C)=move (placeMap v α) (placeMap v β) j (pass v a C):=by
  funext g k
  rfl

theorem Covers.against (co:Covers χ S r c α β hα hm hl) (hd:d<0) (hχ:Cuts d χ)
    (ht:∀σ,twistedRes dyad b σ∈cutGroup χ) (hn:χ a≠χ b)
    (hs:Dual (cutGroup χ) t s n e) (hC:Ready (cutGroup χ) t n e C)
    (hD:Ready (cutGroup χ) s n e D) (hz:Unpriced χ S r C D)
    (hw:pass dyad b C∈Walls (placeMap dyad α) (placeMap dyad β) (t ∘ twistedRes dyad b) n e)
    (hℓ:n*c^2≤ℓ) :
    Against (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) (s ∘ twistedRes dyad a)
      n e (((2:ℕ)^ℓ) • pass dyad a D) (pass dyad a C):=by
  intro j
  rw [←pass_scale]
  have hw':pass dyad b (move α β j C)∈Walls (placeMap dyad α) (placeMap dyad β) (t ∘ twistedRes dyad b) n e:=by
    rw [pass_moved]
    exact Walls_step hw j
  have H:=twin_test hα hm hl hd hχ ht hn hs (moved hC j) (hD.scale ((2:ℕ)^ℓ))
    (co hs (moved hC j) hD (hz.shift j) hℓ) hw'
  rw [pass_moved] at H
  exact H

end ReciprocalSums.CrossPrime.Triad.Bank
end
