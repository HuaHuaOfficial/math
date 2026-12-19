import ReciprocalSums.PrimeSelection.CrossPAnnihilate
import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.LevelStructures.CrossKBOpen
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
variable {α β:ℚ} {p ℓ c:ℕ} {χ:Quad ℚ}

open ReciprocalSums.EllipticCurves.Center ReciprocalSums.TateModule
open ReciprocalSums.WeilPairing.Moving (bounded_power branch_all)
open ReciprocalSums.Selmer (resGal)
variable (sm:RadicalFrame α β) (V:Axes (Geom α β))
include sm in
theorem constant_place (χ:Quad ℚ) (p:ℕ) [Fact p.Prime] (ho:p≠2) :
    ∃c:ℕ,∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (α:ℚ_[p]) (β:ℚ_[p]) ((cutGroup χ).comap (atVertex p a).toMonoidHom) e)≤c:=by
  let H:Subgroup (Γ ℚ_[p]):=(cutGroup χ).comap (atVertex p 1).toMonoidHom
  have oh:IsOpen (H:Set (Γ ℚ_[p])):=(cut_open χ).preimage (atVertex p 1).continuous
  have ha:(α:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr (sm.pos.trans sm.lt).ne'
  have hb:(β:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr sm.pos.ne'
  have hl:(α:ℚ_[p])≠(β:ℚ_[p]):=Rat.cast_injective.ne sm.lt.ne.symm
  obtain ⟨c,hc⟩:=finite_price p ho oh ha hb hl
  refine ⟨c,fun a e=>?_⟩
  have he:(cutGroup χ).comap (atVertex p a).toMonoidHom=H:=by
    ext g
    change χ (a*resGal (Rat.castHom ℚ_[p]) g*a⁻¹)=1 ↔
      χ (1*resGal (Rat.castHom ℚ_[p]) g*1⁻¹)=1
    rw [map_mul,map_mul,map_inv,mul_right_comm (χ a),mul_inv_cancel,one_mul,
      one_mul,inv_one,mul_one]
  rw [he]
  exact hc e


section
variable {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])

include sm hp hr in
theorem bounded_count {g:I→Γ ℚ} (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i))
    (hg:Tendsto (fun i=>action V (g i)) L (𝓝 (action V τ)))
    (hd:(action V τ).det=1) (hτ:(action V τ).trace≠2) :
    ∃a:ℕ,∀ᶠ i in L,¬(2:ℕ)^a ∣ countAt α β (r i):=by

  have ha:=(sm.pos.trans sm.lt).ne'
  have hb:=sm.pos.ne'
  have hab:=sm.lt.ne.symm
  have ht:=TrueTrace.limit V ha hb hab hp hr hf hg hd
  apply bounded_power (x:=1+1-(action V τ).trace)
  · rw [one_add_one_eq_two]
    exact sub_ne_zero.mpr hτ.symm
  have hn:=((ReciprocalSums.DescentCohomology.Turn.prime hr).add_const (1:ℤ_[2])).sub ht
  apply hn.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop (Series.cover α β))] with i hi
  have hs:=Series.away ha hb hab (show ¬r i∣Series.cover α β from
    fun h=>hi.not_ge (Nat.le_of_dvd (Series.cover_pos ha hb hab) h))
  have he:Series.pointTrace (E α β) (r i)=Series.trace (muBar α (r i)) (muBar β (r i)):=
    congrArg Prod.fst hs.2
  simp only [he,Series.trace,countAt,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    sub_sub_cancel]

include sm hp hr in
theorem uniform (hχ:Cuts (-(p:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>action V (g i).val) L (𝓝 (action V τ)))
    (hd:(action V τ).det=1) (hτ:(action V τ).trace≠2) :
    ∃c:ℕ,∀ᶠ i in L,∀a:Γ ℚ,∀e:ℕ,
      Nat.card (Fixed (α:ℚ_[r i]) (β:ℚ_[r i]) ((cutGroup χ).comap (atVertex (r i) a).toMonoidHom) e)≤c:=by
  obtain ⟨b,hb⟩:=bounded_count sm V hp hr (g:=fun i=>(g i).val) hf hg hd hτ
  refine ⟨Nat.card (Cap (Geom α β) b),?_⟩
  filter_upwards [hf,hb,hp.eventually (eventually_gt_atTop 2),
    hp.eventually (eventually_gt_atTop (Series.cover α β)),
    hp.eventually (eventually_gt_atTop α.den),hp.eventually (eventually_gt_atTop β.den),hp.eventually (eventually_gt_atTop p)]
    with i hfi hbi h₂ hmi hα hβ hpi
  intro a e
  rw [branch_all hχ (g i) hfi h₂ hpi a]
  exact count_ceiling (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne.symm h₂ hα hβ hmi hbi e

end
def ceiling (α β:ℚ) (χ:Quad ℚ) (p c:ℕ) : Prop :=
  ∀ [Fact p.Prime],p≠2→∀(a:GI)(e:ℕ),
    Nat.card (Fixed (α:ℚ_[p]) (β:ℚ_[p]) ((cutGroup χ).comap (atVertex p a).toMonoidHom) e)≤c

theorem ceiling_mono {c':ℕ} (hx:ceiling α β χ p c) (hh:c≤c') : ceiling α β χ p c':=
  fun ho a e=>(hx ho a e).trans hh

theorem ceiling_fixed (sm:RadicalFrame α β) (χ:Quad ℚ) (p:ℕ) :
    ∃c,ceiling α β χ p c:=by
  by_cases h:p.Prime ∧ p≠2
  · let _ : Fact p.Prime:=⟨h.1⟩
    obtain ⟨c,hc⟩:=constant_place sm χ p h.2
    exact ⟨c,fun _=>hc⟩
  · exact ⟨0,by intro hp ho;exact False.elim (h ⟨hp.out,ho⟩)⟩

def Ceiling (α β:ℚ) (χ:Quad ℚ) (S:Finset ℕ) (r c:ℕ) : Prop:=
  ∀q:ℕ,q∈S ∨ q=r→ceiling α β χ q c

theorem joint_ceiling (sm:RadicalFrame α β) (V:Axes (Geom α β)) (S:Finset ℕ)
    {I:Type} {L:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {τ:Γ ℚ}
    (hp:Tendsto r L atTop) (hr:∀n,∀ᶠ i in L,r i≡1 [MOD (2^n)])
    (hχ:Cuts (-(ℓ:ℚ)) χ) {g:I→cutGroup χ}
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (g i).val)
    (hg:Tendsto (fun i=>action V (g i).val) L (𝓝 (action V τ)))
    (hd:(action V τ).det=1) (hτ:(action V τ).trace≠2) :
    ∃c:ℕ,∀ᶠi in L, Ceiling α β χ S (r i) c := by
  choose f hu using ceiling_fixed sm χ
  obtain ⟨c,hc⟩:=uniform sm V hp hr hχ hf hg hd hτ
  refine ⟨max (S.sup f) c,?_⟩
  filter_upwards [hc] with i hi
  rintro q (hq|rfl)
  · exact ceiling_mono (hu q) ((Finset.le_sup (f:=f) hq).trans (le_max_left _ _))
  · exact ceiling_mono (show ceiling α β χ (r i) c from fun _=>hi) (le_max_right _ _)


end ReciprocalSums.CrossPrime.Triad.Bank
end
