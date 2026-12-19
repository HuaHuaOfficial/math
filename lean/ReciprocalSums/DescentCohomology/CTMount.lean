import ReciprocalSums.DescentCohomology.CTRotate

/-!
# One fixed companion and one fixed dyadic family
Only choose the bottom pair in each genuine disk once.  It must
work for every subsequent finite strip and every later split prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Quay QSeries.Wheel QSeries.Jet
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {p N q d:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {m δ:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {v:ℕ→cutGroup χ} {l:ℕ→ℕ}

def Mounted (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (d:ℕ)
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom m→+K₂)
    (u:ℤ_[2]ˣ) (D:∀n,Fibre X.S.e X.o n) : Prop :=
  Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    (∀g,Law ιc X.o X.S.e X.πN X.R a g (u.val*(ψ g).toAdd)) ∧
    ∀ᶠ n:ℕ in atTop, d+16<2^n ∧
      ∃B:PowerSeries ℤ_[2],Sound n d u a G (read ιc M m ∘ (D (n+1)).genuine X.πN X.R) B

theorem Metered.mounted (hd:2∣N) (h:Metered χ m δ ψ l v d X M ιc V c) :
    ∃ σ:ℂ→+*K₂, (∀ x, σ (X.o.i x)=incl (X.S.e x)) ∧
    ∃ G:Geom m→+K₂, Calibrated (σ.comp ιc) δ G ∧
      ∃ (a:ClassGroup (𝓞 W)→ℤ_[2]) (u:ℤ_[2]ˣ)
        (D:∀n,Fibre X.S.e X.o n),Mounted ψ d X M ιc a G u D := by
  obtain ⟨σ,hσ,G,hG,a,ha,u,hU,hD⟩:=h
  obtain ⟨n₀,hn⟩:=eventually_atTop.1 hD
  have ht (n:ℕ) : ∃D:Fibre X.S.e X.o (n+1), n₀≤n→d+16<2^n ∧
      ∃B:PowerSeries ℤ_[2],Sound n d u a G (read ιc M m ∘ D.genuine X.πN X.R) B := by
    by_cases hl:n₀≤n
    · obtain ⟨hk,E,_,_,_,B,hB,_⟩:=hn n hl
      exact ⟨E,fun _=>⟨hk,B,hB⟩⟩
    exact ⟨(fibre_exists X.o X.S.e hd _).some,fun h=>False.elim (hl h)⟩
  choose E hE using ht
  let D:∀n,Fibre X.S.e X.o n
    | 0 => (fibre_exists X.o X.S.e hd 0).some
    | n+1 => E n
  refine ⟨σ,hσ,G,hG,a,u,D,ha,?_,?_⟩
  · simpa only [pow_zero,one_mul] using hU
  · filter_upwards [eventually_ge_atTop n₀] with n hn'
    exact hE n hn'

theorem Mounted.clock {a:ClassGroup (𝓞 W)→ℤ_[2]} {G:Geom m→+K₂} {u:ℤ_[2]ˣ}
    {D:∀n,Fibre X.S.e X.o n} (e:Mounted ψ d X M ιc a G u D)
    (hc:Continuous ψ) :
    let b:=(ReciprocalSums.OnePlace.scale u.val).comp ψ
    Continuous b ∧ ∀g,Law ιc X.o X.S.e X.πN X.R a g (b g).toAdd :=
  ⟨(scale_cont _).comp hc,e.2.1⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray

namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open scoped Classical

theorem signed_along {H H':Subgroup GI} (he:H=H') {r h:ℕ} {x:H}
    {ρ:H→*Digit h} (hx:ExactTame H r x) (hρ:Signed r x ρ) :
    2^h∣r-1 ∧ ∃(y:H') (σ:H'→*Digit h),y.val=x.val ∧
      (∀ (t:H) (t':H'),t.val=t'.val → ρ t=σ t') ∧
      TestAt (relations H' r) y ∧ Signed r y σ := by
  subst H'
  exact ⟨hx.allowed hρ,x,ρ,rfl,fun _ _ hv=>congrArg ρ (Subtype.ext hv),hx.2.1,hρ⟩

end ReciprocalSums.DescentCohomology.Stage
end
