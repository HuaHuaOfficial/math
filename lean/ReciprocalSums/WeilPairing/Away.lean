import ReciprocalSums.WeilPairing.Motion
import ReciprocalSums.WeilPairing.Odd

/-! # One price for all odd places, including the moving conductor
Only places outside S and the moving r require the two inertia vanishings.
The same price works for all conjugate places and all clock precisions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank Filter Descent Clock
open scoped Classical Topology
variable {K p:ℕ} {χ:Quad ℚ} {m ε:ℚ} (s:Sample K ε m)

theorem pass_scale (v:Site) (a:Γ ℚ) (D:Row m) (d:ℕ) :
    pass v a (d • D)=d • pass v a D:=by
  funext g j
  change twistedPoint v a m (d • D (twistedRes v a g) j)=
    d • twistedPoint v a m (D (twistedRes v a g) j)
  rw [map_nsmul]

include s in
theorem finite_places (χ:Quad ℚ) (S:Finset ℕ) :
    ∃c:ℕ,∀q:ℕ,∀[Fact q.Prime],q≠2→q∈S→∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (m:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c:=by
  have h (q:ℕ) : ∃c:ℕ,∀[Fact q.Prime],q≠2→∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (m:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c:=by
    by_cases hq:q.Prime ∧ q≠2
    · letI:Fact q.Prime:=⟨hq.1⟩
      obtain ⟨c,hc⟩:=constant_place s χ q hq.2
      refine ⟨c,?_⟩
      intro _ _
      exact hc
    refine ⟨0,?_⟩
    intro hp ho
    exact (hq ⟨hp.out,ho⟩).elim
  choose b hb using h
  refine ⟨S.sup b,?_⟩
  intro q hq ho hs a e
  exact (hb q ho a e).trans (Finset.le_sup (f:=b) hs)

variable {n e b c:ℕ} {t u:Γ ℚ→ℕ} {C D:Row m}
include s in
theorem paid_at (q:ℕ) [Fact q.Prime] (ho:q≠2) (a:Γ ℚ)
    (ht:Dual (cutGroup χ) t u n e) (hc:Ready (cutGroup χ) t n e C)
    (hd:Ready (cutGroup χ) u n e D)
    (hh:Nat.card (Fixed (m:ℚ_[q]) ((cutGroup χ).comap (atVertex q a).toMonoidHom) e)≤c)
    (hb:n*c^2≤b) :
    Split ((cutGroup χ).comap (twistedRes (vertex q) a).toMonoidHom) (2^e)
      (mix (place_ne_zero (vertex q) s.gates.1.ne') (place_ne_one (vertex q) s.gates.2.1.ne)
        (u ∘ twistedRes (vertex q) a) n e (pass (vertex q) a C) (pass (vertex q) a (((2:ℕ)^b) • D))):=by
  let H:Subgroup (Γ ℚ_[q]):=(cutGroup χ).comap (atVertex q a).toMonoidHom
  have oh:IsOpen (H:Set (Γ ℚ_[q])):=(cut_open χ).preimage (atVertex q a).continuous
  have hm:(m:ℚ_[q])≠0:=by exact_mod_cast s.gates.1.ne'
  have hl:(m:ℚ_[q])≠1:=by exact_mod_cast s.gates.2.1.ne
  have hq:=open_price q ho oh hm hl hh
  rw [pass_scale]
  exact charge_cup (place_ne_zero (vertex q) s.gates.1.ne')
    (place_ne_one (vertex q) s.gates.2.1.ne) (ht.at_place (vertex q) a)
    (hc.at_place (vertex q) a) (hd.at_place (vertex q) a) hq hb

variable {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])

include hp hr in
theorem all_odd (hχ:Cuts (-(p:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>J_matrix s (g i).val) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1) (hτ:(J_matrix s τ).trace≠2) (S:Finset ℕ) :
    ∃c:ℕ,∀ᶠ i in L,∀{n e b:ℕ} {t u:Γ ℚ→ℕ} {C D:Row m},
      Dual (cutGroup χ) t u n e → Ready (cutGroup χ) t n e C → Ready (cutGroup χ) u n e D →
      (∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→q≠r i→∀g∈cutGroup χ,AtInertia q g→C g=0 ∧ D g=0) →
      n*c^2≤b → ∀q:ℕ,∀[Fact q.Prime],q≠2→∀a:Γ ℚ,
      Split ((cutGroup χ).comap (twistedRes (vertex q) a).toMonoidHom) (2^e)
        (mix (place_ne_zero (vertex q) s.gates.1.ne') (place_ne_one (vertex q) s.gates.2.1.ne)
          (u ∘ twistedRes (vertex q) a) n e (pass (vertex q) a C) (pass (vertex q) a (((2:ℕ)^b) • D))):=by
  obtain ⟨A,hA⟩:=finite_places s χ S
  obtain ⟨B,hB⟩:=uniform s hp hr hχ (g:=g) hf hg hd hτ
  refine ⟨max A B,?_⟩
  filter_upwards [hB] with i hi
  intro n e b t u C D ht hC hD hz hb q hq ho a
  by_cases hs:q∈S
  · exact paid_at s q ho a ht hC hD ((hA q ho hs a e).trans (le_max_left A B)) hb
  by_cases hr':q=r i
  · subst q
    exact paid_at s (r i) ho a ht hC hD ((hi a e).trans (le_max_right A B)) hb
  apply Unramified.global_rows q ho (cut_open χ) a (place_ne_zero (vertex q) s.gates.1.ne')
    (place_ne_one (vertex q) s.gates.2.1.ne) ht hC (hD.scale ((2:ℕ)^b))
  intro g hg hI
  obtain ⟨h,h'⟩:=hz q ho hs hr' g hg hI
  exact ⟨h,by rw [Pi.smul_apply,h',smul_zero]⟩

end ReciprocalSums.WeilPairing.Moving
