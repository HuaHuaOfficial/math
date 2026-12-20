import ReciprocalSums.DescentConditions.CrossDRow
import ReciprocalSums.DescentConditions.CrossDPaid
import ReciprocalSums.DescentConditions.CrossDBare
import ReciprocalSums.Cohomology.CrossMTable
import ReciprocalSums.PrimeSelection.CrossPShift

/-! Exactly one sheet. All logarithmic identifications are pulled back
only through the prescribed local coordinate change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Dyadic CM.Return.Landing
open CM.AxisPair.Angle (address Pair layer inertia_quiet)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.CrossDyad.Node
open ReciprocalSums.Frobenius
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {α β:ℚ}

namespace Pulse
def Billed {B:Type} [AddCommGroup B] (g:G) (x:Unram.L) (n:ℕ)
    (t:G→*Multiplicative B) (Z:Points (α:C) (β:C)→+C)
    (Y:B→Geom (α:k₂) (β:k₂)) (c:B→k₂) : Prop :=
  ∀(d:Disk.Key α) (L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C),
    ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) L →
      (∀P,CM.Tate.incl (Disk.root α)*Z (Disk.overC d β P)=L P) →
        SplitBill (m:=β/α) g x n t L ((Disk.overA d β).symm ∘ Y) c
end Pulse

namespace Angle
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N:ℕ} {f:Form p N} {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {w:ℤ} {z:ClassGroup A→O}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {lg₀:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {ha:α≠0} {hm:β≠0} {hl:α≠β} {e:A→+*O}
    {δ:ℚ} {logG:Geom α β→+C}

private theorem whole_pile {D J:Type} [AddCommGroup D] [Fintype D] [Fintype J]
    (η:AddChar D C) (c:J→D) (Y:J→Geom α β) (Z:Geom α β→+C) :
    weighted η id (Z ∘ AxisPair.Integral.pile c Y)=weighted η c (Z ∘ Y) := by
  unfold weighted AxisPair.Integral.pile
  simp only [Function.comp_apply,id,map_sum,apply_ite Z,map_zero,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem Table.bare_translated
    (T:Table o π π₀ ιc e R P ha hm hl M w z b lg₀ a ρ) :
    ∀g:cutGroup χ,∃τ:Equiv.Perm (Pair A r),∀i,
      address lg₀ a (τ i)=address lg₀ a i+(ρ g).toAdd ∧
      G5.CTSk.act (stable α β) g.val (pay ιc M α β 1 o π₀ R P i)=pay ιc M α β 1 o π₀ R P (τ i) := by
  intro g
  obtain ⟨τ,hτ⟩:=T.centerMark g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  simp only [pay,one_smul]
  exact move_value M α β (hτ i).2

theorem Table.joint (s:Packet α β)
    (T:Table o π π₀ ιc e R P ha hm hl M w z b lg₀ a ρ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ρ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) {g:G} (hg:cyclo 2 g)
    {v:ℕ→Unram.L} {u:ℕ→ℕ→ℚ_[2]} (hv:Compatible g v) (he:ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.Corrects g v u)
    {Z:Points (α:C) (β:C)→+C} (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ logG)
    {k q:ℕ} {Y:∀n,AxisPair.Pulse.Test n→AxisPair.Pulse.Test h→C}
    (raw:AxisPair.Pulse.FiniteSheet k q h (AxisPair.Pulse.centralProduct (Triad.Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y) :
    let V:=AxisPair.Integral.pile (address lg₀ a) (pay ιc M α β 1 o π₀ R P)
    let d:=(localShift hχ b₀ ρ g).toAdd
    ∃W:Sheet O, SheetAt k q h (AxisPair.Pulse.centralProduct (Triad.Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y W ∧
      ∃c wave:ReciprocalSums.DescentCohomology.Ink.I h→O, (∀i,‖c i‖≤1/2) ∧
      Pulse.Billed (α:=α) (β:=β) g (v h) h (branchMap hχ b₀ ρ) Z (branchAt α β b₀ ∘ V) (fun i=>(c i:ℚ_[2])) ∧
      PowerSeries.constantCoeff W=stamp wave ∧
      FinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) (he.adjust d) (gate d) c wave := by
  intro V d
  obtain ⟨W,hW⟩:=finite_sheet raw
  obtain ⟨wave,hx,hf⟩:=hW.base
  have hc:∀w:cutGroup χ,∀i,G5.CTSk.act (stable α β) w.val (V i)=V (i+(ρ w).toAdd) :=
    AxisPair.Integral.pile_equivariant (diagram α β) ρ (address lg₀ a) (pay ιc M α β 1 o π₀ R P) T.bare_translated
  have hw:∀η,hear Tate.incl η wave=
      weighted η id (logG ∘ V)*weighted η⁻¹ id (logG ∘ V) := by
    intro η
    unfold V
    rw [whole_pile,whole_pile]
    exact hf η
  obtain ⟨e₀,L,hL,hEL⟩:=hZ
  have hi:∀σ∈inertia,branchMap hχ b₀ ρ σ=1 :=
    fun σ hσ=>inertia_quiet hr hs ⟨_,cut_send hχ b₀ σ⟩ (local_inertia b₀ hσ)
  have hV:Shift (branchMap hχ b₀ ρ) (Disk.back β e₀ b₀ ∘ V) := by
    intro σ i
    simp only [Function.comp_apply]
    rw [Disk.back_act]
    exact congrArg (Disk.back β e₀ b₀) (hc ⟨_,cut_send hχ b₀ σ⟩ i)
  have hcmp:=Disk.on_row s e₀ hd hG hL hg hi V hV
  obtain ⟨c,hn,hc',hf'⟩:=charged (Y:=logG ∘ V) (δ:=δ) (u:=Disk.root α)
    s.node_depth hg hv he hL hV hi hcmp hw
  refine ⟨W,hW,c,wave,hn,?_,hx,hf'⟩
  intro e' L' _ he'
  have eq:L'=L := by
    ext P
    rw [←he',←hEL]
    <;> rfl
  subst L'
  exact hc'

end Angle
end ReciprocalSums.CrossPrime.Triad
end
