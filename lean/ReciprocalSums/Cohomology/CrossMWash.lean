import ReciprocalSums.Cohomology.CrossMBill
import ReciprocalSums.LevelStructures.CrossKDWash

/-! Subtract rows at the same physical board, then pass to the exact lower precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

def Cluster (hα:α≠0) (hm:β≠0) (hl:α≠β) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₁ F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (u:G₂→Address n h)
    (e L:ℕ) (Y:Fin L → Tape (α:cutField χ) (β:cutField χ) (Q.raised k)):Prop:=
  ∃(hv:Wave e a) (hu:Hand u) (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e),
      ∀l,∃hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (Y l),
      (∃v₀ w,hx.atSite F₁=(Triad.Duo.Dial.source M) a v₀ D₀+
        point (rotor (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) hv hu) w) ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i α β a (Y l) c) 0 p' z'

variable {A M} {hα:α≠0} {hm:β≠0} {hl:α≠β} {E L t₀ D₁:ℕ}
    {Y:Fin L → Tape (α:cutField χ) (β:cutField χ) (Q.raised k)} {X:Fin (2^D₁+1) → Tape (α:cutField χ) (β:cutField χ) (Q.raised k)} {b₁:ℕ}
    {q:Fin (2^D₁+1)→Fin L}

theorem Crowd.cluster (hC:Crowd A M hα hm hl i F₁ F₂ s v B a b u γ ζ f x Z E L) :
    ∃Y:Fin L → Tape (α:cutField χ) (β:cutField χ) (Q.raised k),Function.Injective Y ∧
    (∀l,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) E (Y l)) ∧
    Cluster A M hα hm hl i F₁ F₂ s v B a b u E L Y := by
  obtain ⟨hw,hu,D,_,Y,hy,hY⟩:=hC
  exact ⟨Y,hy,fun l=>(hY l).choose,hw,hu,D,hY⟩

theorem Cluster.precision (h:Cluster A M hα hm hl i F₁ F₂ s v B a b u E L Y)
    (hi:Function.Injective (fun l=>(2:ℕ)^t₀ • X l))
    (hx:∀l,X l=(2:ℕ)^b₁ • (Y (q l)-Y (q 0))) : t₀+1 ≤ E := by
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨hw,hu,D,hY⟩:=h
  have h0 (l:Fin L):(2:ℕ)^t₀ • Y l=0:=by
    obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show E ≤ t₀ from Nat.lt_succ_iff.mp hn)
    rw [hd,pow_add,mul_smul,smul_comm]
    have he:(2:ℕ)^E • Y l=0:=by
      funext g
      apply AddMonoidHom.ext
      intro z
      exact (hY l).choose.capped g z
    rw [he,smul_zero]
  have h1 (l:Fin (2^D₁+1)):(2:ℕ)^t₀ • X l=0:=by
    rw [hx,smul_comm,smul_sub,h0,h0,sub_self,smul_zero]
  have hh:0<(2:ℕ)^D₁:=by positivity
  have hh' : (⟨1,by omega⟩:Fin (2^D₁+1))=0 := hi ((h1 _).trans (h1 _).symm)
  exact Nat.one_ne_zero (congrArg Fin.val hh')

theorem Cluster.quiet (h:Cluster A M hα hm hl i F₁ F₂ s v B a b u E L Y)
    (hi:Function.Injective (fun l=>(2:ℕ)^t₀ • X l))
    (hx:∀l,X l=(2:ℕ)^b₁ • (Y (q l)-Y (q 0)))
    (ha:Wave (t₀+1) a) (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0)
    (l:Fin (2^D₁+1)) (hX:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) (t₀+1) (X l)):
    Triad.Duo.Dial.Quiet M (ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) ((ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) ha hu ht ho (hX.atSite F₁):=by
  have hE:t₀+1 ≤ E:=Cluster.precision h hi hx
  obtain ⟨hw,_,D,hY⟩:=h
  obtain ⟨h₁,⟨c₁,p₁,hc₁⟩,_⟩:=hY (q l)
  obtain ⟨h₂,⟨c₂,p₂,hc₂⟩,_⟩:=hY (q 0)
  have hY₁:Triad.Duo.Dial.Quiet M (ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) ((ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl)
      hw hu ht ho (h₁.atSite F₁):=Triad.Duo.Dial.Quiet.ordinary hc₁
  have hY₂:Triad.Duo.Dial.Quiet M (ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) ((ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl)
      hw hu ht ho (h₂.atSite F₁):=Triad.Duo.Dial.Quiet.ordinary hc₂
  refine Triad.Duo.Dial.Quiet.cut hE (hY₁.diff hY₂ ((2:ℕ)^b₁)) ?_
  intro g z
  refine (hX.atSite_apply F₁ g z).trans ?_
  rw [hx]
  simp only [Pi.smul_apply,Pi.sub_apply,AddMonoidHom.nsmul_apply,
    AddMonoidHom.sub_apply,map_nsmul,map_sub] <;> rfl
end Braid
end ReciprocalSums.CrossPrime.Triad

end
