import ReciprocalSums.Cohomology.CrossMSweep
import ReciprocalSums.ModularForms.CrossHStripe
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]

def twin (r:ℕ→ℕ) (U:Ultrafilter ℕ):Ultrafilter (ℕ×ℕ):=
  (U.map r).bind fun j=>U.map (Prod.mk j)

theorem twin_iff (r:ℕ→ℕ) (U:Ultrafilter ℕ) (P:ℕ×ℕ→Prop):
    (∀ᶠ j in (twin r U:Filter (ℕ×ℕ)),P j)↔
      ∀ᶠ i in (U:Filter ℕ),∀ᶠ j in (U:Filter ℕ),P (r i,j):=Iff.rfl

theorem twin_first {r:ℕ→ℕ} {U:Ultrafilter ℕ} (hr:Tendsto r U atTop):
    Tendsto Prod.fst (twin r U:Filter (ℕ×ℕ)) atTop:=by
  apply tendsto_atTop.2
  intro b
  apply (twin_iff r U _).mpr
  filter_upwards [hr.eventually (eventually_ge_atTop b)] with i hi
  exact Eventually.of_forall fun _=>hi

theorem twin_last (r:ℕ→ℕ) (U:Ultrafilter ℕ):
    Tendsto Prod.snd (twin r U:Filter (ℕ×ℕ)) U:=by
  refine tendsto_def.2 fun A hA=>?_
  exact (twin_iff r U (fun j=>j.2∈A)).mpr (Eventually.of_forall fun _=>hA)

variable {χ:Quad ℚ} {J:Type} [Fintype J] {m₀ m₁:ℚ}
    {n d N k:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m₀ m₁))
    {F:cutField χ→+*ℚ_[2]} {s v:ℕ→Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {r:ℕ→ℕ} {u:Ultrafilter ℕ}

local notation "Row" => Tape (m₀:cutField χ) (m₁:cutField χ) (Q.raised k)

theorem germ (hp:N.Prime) (hm:N%16=7) (hp':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hr:∀j,(r j).Prime)
    (hα:m₀≠0) (h₀:m₁≠0) (h₁:m₀≠m₁) (hk:0<k)
    (P:∀j e L:ℕ,(Fin L→Row)→Prop)
    (hP:∀c:ℕ,∀ᶠ e in atTop,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+c))→Row,Function.Injective X ∧
      (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
      P j e _ X):
    ∃Y:Fin (2^d+1)→ℕ×ℕ→Row,
      (∀l j g z,(2:ℕ)^(j.1+1) • Y l j g z=0) ∧
      ∀ᶠ j in (twin r u:Filter (ℕ×ℕ)),
      Function.Injective (fun l=>(2:ℕ)^j.1 • Y l j) ∧
      (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
        F (Q.raised k) (j.1+1) (Y l j)) ∧
      ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
        P j.2 e L X ∧ ∀l,Y l j=(2:ℕ)^b • (X (z l)-X (z 0)):=by
  have hα':(m₀:cutField χ)≠0:=by exact_mod_cast hα
  have h₀':(m₁:cutField χ)≠0:=by exact_mod_cast h₀
  have h₁':(m₀:cutField χ)≠(m₁:cutField χ):=by exact_mod_cast h₁
  let B:=fun t=>budget Q k S (m₀:cutField χ) (m₁:cutField χ) t d
  have hh (t:ℕ):∃e:ℕ,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+B t))→Row,Function.Injective X ∧
       (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
       P j e _ X:=(hP (B t)).exists
  choose a ha using hh
  let good (j:ℕ×ℕ) (Y:Fin (2^d+1)→Row):Prop:=
    Function.Injective (fun l=>(2:ℕ)^j.1 • Y l) ∧
      (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
        F (Q.raised k) (j.1+1) (Y l)) ∧
      ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
        P j.2 e L X ∧ ∀l,Y l=(2:ℕ)^b • (X (z l)-X (z 0))
  have hgood (t:ℕ):∀ᶠ j in (u:Filter ℕ),∃Y,good (t,j) Y:=by
    filter_upwards [ha t] with j hj
    obtain ⟨X,hX,hX',hX''⟩:=hj
    obtain ⟨ht,hw⟩:=ReciprocalSums.DescentCohomology.Radial.pin_count hp hm hp' hχ he hc hS (hr j) F
    obtain ⟨b,hb,z,hz,hz'⟩:=strict_stripe (d:=d) hα' h₀' h₁' hk ht hw hX hX' t
      (by rw [Fintype.card_fin])
    exact ⟨fun l=>(2:ℕ)^b • (X (z l)-X (z 0)),hz,hz',a t,b,_,hb,X,z,hX'',fun _=>rfl⟩
  have hex (j:ℕ×ℕ):∃Y:Fin (2^d+1)→Row,(∀l g z,(2:ℕ)^(j.1+1) • Y l g z=0) ∧
      ((∃W,good j W) → good j Y):=by
    by_cases h:∃Y,good j Y
    · obtain ⟨Y,hY⟩:=h
      exact ⟨Y,fun l=>(hY.2.1 l).capped,fun _=>hY⟩
    exact ⟨0,fun l g z=>by simp,fun hn=>False.elim (h hn)⟩
  choose Y hY hY' using hex
  refine ⟨fun l j=>Y j l,fun l j=>hY j l,?_⟩
  apply (twin_iff r u _).mpr
  exact Eventually.of_forall fun w=>(hgood (r w)).mono fun j hj=>hY' (r w,j) hj

theorem sweep (hp:N.Prime) (hm:N%16=7) (hp':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hr:∀j,(r j).Prime) (hr':Tendsto r u atTop)
    (hα:m₀≠0) (h₀:m₁≠0) (h₁:m₀≠m₁) (hk:0<k)
    (B:Module.Basis J O (Q.space k))
    (P:∀j e L:ℕ,(Fin L→Row)→Prop)
    (hP:∀c:ℕ,∀ᶠ e in atTop,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+c))→Row,Function.Injective X ∧
      (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
      P j e _ X):
    ∃Y:Fin (2^d+1)→ℕ×ℕ→Row,
      ((∀l j g z,(2:ℕ)^(j.1+1) • Y l j g z=0) ∧
        ∀ᶠ j in (twin r u:Filter (ℕ×ℕ)),
        Function.Injective (fun l=>(2:ℕ)^j.1 • Y l j) ∧
        (∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
          F (Q.raised k) (j.1+1) (Y l j)) ∧
        ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
          P j.2 e L X ∧ ∀l,Y l j=(2:ℕ)^b • (X (z l)-X (z 0))) ∧
      ∃(w:ℕ) (D:Fin w→World χ (ℕ×ℕ) (Q.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O), d<w ∧
        (∀l,D l∈envelope U (twin r u) (symbol A B (twin r u) (s ∘ Prod.snd) (v ∘ Prod.snd))
          (strictSet A (twin r u) F)) ∧
        (∀l,D l∈Submodule.span O (Set.range
          (fun j=>reading A i U (twin r u) (fun w=>w.1+1) (Y j)))) ∧
        LinearIndependent ℚ_[2] (fun l=>rational (D l)):=by
  obtain ⟨Y,ht,hy⟩:=germ i hp hm hp' hχ he hc hS hr hα h₀ h₁ hk P hP
  refine ⟨Y,⟨ht,hy⟩,?_⟩
  exact froth (S:=s ∘ Prod.snd) (W:=v ∘ Prod.snd)
    (N:=fun j=>outside ρ (r j.2) S) (F:=F)
    A i U he B (twin_first hr') Y ht (hy.mono fun _ h=>h.2.1) (hy.mono fun _ h=>h.1)


end ReciprocalSums.CrossPrime.Triad.Shore
end
