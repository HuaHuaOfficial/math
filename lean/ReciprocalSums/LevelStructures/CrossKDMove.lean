import ReciprocalSums.LevelStructures.CrossKDSource
import ReciprocalSums.DescentConditions.CrossDGlide

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (layer)
open ReciprocalSums.WeilPairing (push times_nat)
open ReciprocalSums.DescentCohomology.Bank OddBound Finset
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Exact)
variable {α β:ℚ} {V:Type} [CommRing V] [Algebra O V]
  {J I:Type} [Fintype J] [AddCommGroup I]
  {e:ℕ} {s:G→I} {a:I→V}
local notation "R" => ((β/α:ℚ):k)
local notation "W" => Geom (α:k) (β:k)

theorem down_act (d:Disk.Key α) (g:G) (X:W) :
    ReciprocalSums.Selmer.act R g ((Disk.overA d β).symm X)=
    (Disk.overA d β).symm (G5.CTSk.act (stable (α:k) (β:k)) g X) := by
  apply (Disk.overA d β).injective
  rw [←Disk.act_turn,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem shifted_down (d:Disk.Key α) (f:I→W) (g:G) (j:I) :
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.shifted R s (fun i=>(Disk.overA d β).symm (f i)) g j =
      (Disk.overA d β).symm (shifted (α:k) (β:k) s f g j) := by
  rw [ReciprocalSums.EllipticCurves.Tower.Binary.Duo.shifted,shifted,down_act,map_sub]

def down (d:Disk.Key α) (D:Board (α:k) (β:k) s e) :
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Board R s e :=
  ⟨fun i=>(Disk.overA d β).symm (D.val i),by
    intro g j
    rw [shifted_down,←map_nsmul,D.property,map_zero]⟩

def up (d:Disk.Key α) (β:ℚ) (D:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Board ((β/α:ℚ):k) s e) :
    Board (α:k) (β:k) s e :=
  ⟨fun i=>Disk.overA d β (D.val i),by
    intro g j
    have h:=D.property g j
    apply (Disk.overA d β).symm.injective
    rw [map_nsmul,←shifted_down,map_zero]
    simpa only [AddEquiv.symm_apply_apply] using h⟩

lemma down_up (d:Disk.Key α) (β:ℚ) (D:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Board ((β/α:ℚ):k) s e) :
    down d (up d β D)=D := by
  apply Subtype.ext
  funext i
  exact (Disk.overA d β).symm_apply_apply _

def under (d:Disk.Key α) (Y:Tangent V (α:k) (β:k) e) : ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Tangent V R e :=
  AddMonoidHom.mk' (fun v:V => (⟨(Disk.overA d β).symm (Y v).val,
    by
      change (2:ℕ)^e • (Disk.overA d β).symm (Y v).val=0
      rw [←map_nsmul,show (2:ℕ)^e • (Y v).val=0 from (Y v).property,map_zero]⟩ :
      ReciprocalSums.DescentCohomology.OddBound.Vect R e))
    (fun v w=>Subtype.ext (by
      change (Disk.overA d β).symm (Y (v+w)).val=(Disk.overA d β).symm (Y v).val+(Disk.overA d β).symm (Y w).val
      rw [map_add Y]; exact map_add (Disk.overA d β).symm _ _))

theorem exact_down [Fintype I] (M:Dial J V)
    (d:Disk.Key α) (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k))
    (hm':R≠0) (hl':R≠1) (ha:Wave e a) (hs:Hand s) (c:V) (D:Board (α:k) (β:k) s e)
    (he:Exact (rotor hα hm hl ha hs) (Dial.source M a c D)) :
    Exact (ReciprocalSums.EllipticCurves.Tower.Binary.Duo.rotor hm' hl' ha hs) (ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial.source M a c (down d D)) := by
  obtain ⟨Y,hY⟩:=he
  refine ⟨under d Y,fun g=>?_⟩
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  rw [ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial.source_value]
  have hv:=congrArg (fun f:Tangent V (α:k) (β:k) e=>(f v).val) (hY g)
  change (Dial.source M a c D g v).val=
    G5.CTSk.act (stable (α:k) (β:k)) g (Y (a (s g)*v)).val-(Y v).val at hv
  rw [Dial.source_value] at hv
  change _=ReciprocalSums.Selmer.act R g ((Disk.overA d β).symm (Y (a (s g)*v)).val)-
    (Disk.overA d β).symm (Y v).val
  rw [down_act,←map_sub,←hv,map_sum]
  refine sum_congr rfl fun i _=>?_
  rw [map_nsmul]
  exact congrArg (fun x:ReciprocalSums.Selmer.Geom R=>
    (PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val • x)
    (shifted_down (s:=s) d D.val g i)

theorem ratio_regular (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k)) :
    R≠0 ∧ R≠1 := by
  rw [Rat.cast_div]
  exact ⟨div_ne_zero hm hα,fun h=>hl ((div_eq_one_iff_eq hα).mp h).symm⟩


end ReciprocalSums.CrossPrime.Triad.Duo
end
