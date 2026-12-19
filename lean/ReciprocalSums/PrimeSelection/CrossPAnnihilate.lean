import ReciprocalSums.PrimeSelection.CrossPFiniteFix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ ι Ω emb_zero Quad Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.Shear WeierstrassCurve
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Good (store inc drop Sp spec rat_place)
open ReciprocalSums.EllipticCurves.Inert (Specializes)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.WeilPairing.Moving (Compatible reduced_base loc cut_exponent geometric_place)
open ReciprocalSums.DescentCohomology.Bank (Cap)
open OddBound Filter ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
variable {α β:ℚ} {r:ℕ} [hr:Fact r.Prime] {γ:Γ ℚ}

def countAt (α β:ℚ) (p:ℕ) [Fact p.Prime] : ℕ :=
  Nat.card (Points (muBar α p) (muBar β p))

variable (ha:α≠0) (hb:β≠0) (hab:α≠β)
include ha hb hab in
theorem annihilate (h₂:2<r) (hα:α.den<r) (hβ:β.den<r) (hc:Series.cover α β<r)
    {e:ℕ} {X:Geom α β} (hx:(2:ℕ)^e • X=0)
    (hfix:∀g:Γ ℚ_[r], G5.CTSk.act (stable (α:ℚ_[r]) (β:ℚ_[r])) g (put α β r 1 X)=
      put α β r 1 X) :
    countAt α β r • X=0:=by
  have hn : ¬r∣Series.cover α β:=fun h=>hc.not_ge (Nat.le_of_dvd (Series.cover_pos ha hb hab) h)
  have hd:=(Series.away ha hb hab hn).1
  obtain ⟨k,hk,hchar,halg,ρ,hr'⟩:=geometric_place r
  have hu:=rat_place (m:=α) (ℓ:=r) ρ hα
  have hv:=rat_place (m:=β) (ℓ:=r) ρ hβ
  have he:=good_fiber k hd
  have hw:=delta_ne (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab)
  obtain ⟨F,hF⟩:=specialization (ℓ:=r) hu hv hw he
    (halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab))
  apply (exact_two hu hv hw he hF).inj_tors e
  · rw [smul_comm,hx,smul_zero]
  have hfix':=finite_fix hr' (u:=muBar α r) (t:=muBar β r) (hF X) hfix
  have hp:=Series.counted_power h₂ hd (F X)
  rw [hfix',hfix',Series.trace,sub_smul,add_smul,natCast_zsmul,natCast_zsmul,one_smul,
    add_comm (F X)] at hp
  rw [map_nsmul]
  exact (sub_eq_self.mp hp.symm)

include ha hb hab in
theorem count_ceiling (h₂:2<r) (hα:α.den<r) (hβ:β.den<r) (hc:Series.cover α β<r)
    {a:ℕ} (hd:¬(2:ℕ)^a ∣ countAt α β r) (e:ℕ) :
    Nat.card (Fixed (α:ℚ_[r]) (β:ℚ_[r]) ⊤ e)≤Nat.card (Cap (Geom α β) a):=by
  letI:=finite_vectors ha hb hab a
  choose f hk he using fun P:Fixed (α:ℚ_[r]) (β:ℚ_[r]) ⊤ e=>
    lift_at ha hb hab r e P.val.val P.val.property
  have hh (P:Fixed (α:ℚ_[r]) (β:ℚ_[r]) ⊤ e) : (2:ℕ)^a • f P=0:=by
    apply cut_exponent (hk P) _ hd
    apply annihilate ha hb hab h₂ hα hβ hc (hk P)
    intro g
    rw [he]
    exact P.property g trivial
  apply Nat.card_le_card_of_injective (fun P=>(⟨f P,hh P⟩:Cap (Geom α β) a))
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact (he P).symm.trans ((congrArg (put α β r 1)
    (congrArg Subtype.val h)).trans (he Q))

end ReciprocalSums.CrossPrime.Triad.Bank
end
