import ReciprocalSums.DescentConditions.CrossDNorm
import ReciprocalSums.LevelStructures.CrossKPeriod
import ReciprocalSums.DescentCohomology.CTFrobLog

/-! A fixed dyadic root on the selected cubic. This is a local change of
coordinates, not a global identification of the two curves. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ Ω)
open ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {α β:ℚ}

namespace Disk

def root (α:ℚ) : O := if h:∃u:O,(u:k)^2=(α:k) then h.choose else 0

structure Key (α:ℚ) : Prop where
  sq : (root α:k)^2=(α:k)
  nz : α≠0

theorem Key.nonzero (d:Key α) : (root α:k)≠0 := by
  intro h
  have he:=d.sq
  rw [h,zero_pow (by decide:2≠0)] at he
  exact (Rat.cast_ne_zero.mpr d.nz : (α:k)≠0) he.symm

theorem Key.complex (d:Key α) : (CM.Tate.incl (root α))^2=(α:C) := by
  change (j₂ (root α:k))^2=_
  rw [←map_pow,d.sq,map_ratCast]

theorem Key.cnz (d:Key α) : CM.Tate.incl (root α)≠0 := by
  change j₂ (root α:k)≠0
  exact (map_ne_zero j₂).mpr d.nonzero

def turn {F:Type} [Field F] [DecidableEq F] {u a b t:F}
    (hu:u≠0) (ha:u^2=a) (hb:a*t=b) : ReciprocalSums.EllipticCurves.Points t ≃+ Points a b :=
  let h₁ : a=u^2*1 := by rw [ha,mul_one]
  let h₂ : b=u^2*t := by rw [ha,hb]
  AddEquiv.ofBijective ((reframe hu h₁ h₂).comp (legAs t))
    ((reframe_bijective hu h₁ h₂).comp (legAs_bijective _))

theorem ratio {F:Type} [Field F] [CharZero F] (d:Key α) (β:ℚ) :
    (α:F)*((β/α:ℚ):F)=(β:F) := by
  rw [Rat.cast_div,mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr d.nz)]

def overC (d:Key α) (β:ℚ) : ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C) ≃+ Points (α:C) (β:C) :=
  turn d.cnz d.complex (ratio d β)

def overK (d:Key α) (β:ℚ) : ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k) ≃+ Points (α:k) (β:k) :=
  turn d.nonzero d.sq (ratio d β)

def overA (d:Key α) (β:ℚ) :
    ReciprocalSums.Selmer.Geom ((β/α:ℚ):k) ≃+ Geom (α:k) (β:k) :=
  turn (u:=ι k (root α:k)) (by exact (map_ne_zero (ι k)).mpr d.nonzero)
    (by rw [←map_pow,d.sq]) (by rw [←map_mul,ratio d β])

end Disk

theorem Packet.disk (M:Packet α β) : Disk.Key α := by
  obtain ⟨γ,hγ,hγ'⟩:=M.scale_at_two
  have hn:‖γ‖≤1 := by
    have h : ‖γ‖^2=1/16 := by rw [←norm_pow,hγ',M.norm_first]
    nlinarith [norm_nonneg γ]
  have hx : ∃u:O,(u:k)^2=(α:k) := ⟨⟨γ,hn⟩,hγ'⟩
  refine ⟨?_,(M.positive.1.trans M.positive.2).ne'⟩
  rw [Disk.root,dif_pos hx]
  exact hx.choose_spec

def NormalLog (Z:Points (α:C) (β:C)→+C) : Prop :=
  ∃ (d:Disk.Key α) (L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C),
    ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) L ∧
    ∀P, CM.Tate.incl (Disk.root α)*Z (Disk.overC d β P)=L P

theorem Packet.cbound (M:Packet α β) : ‖1-((β/α:ℚ):C)‖≤1/4 := by
  have h:=M.norm_m
  rw [← PadicComplex.norm_extends' 2 (1-((β/α:ℚ):k))] at h
  change ‖j₂ (1-((β/α:ℚ):k))‖ ≤ 1/4 at h
  simpa only [map_sub,map_one,map_ratCast] using h

theorem Packet.normal_log (M:Packet α β) :
    ∃Z:Points (α:C) (β:C)→+C,NormalLog (α:=α) (β:=β) Z := by
  obtain ⟨L,hL⟩:=Tube.extend M.cbound
  let e:=Disk.overC M.disk β
  let Z:=AddMonoidHom.mk' (fun P:Points (α:C) (β:C)=>
    L (e.symm P)/CM.Tate.incl (Disk.root α)) (by intro P Q;rw [map_add,map_add,add_div])
  refine ⟨Z,M.disk,L,hL,?_⟩
  intro P
  change CM.Tate.incl (Disk.root α)*(L (e.symm (e P))/CM.Tate.incl (Disk.root α))=L P
  rw [e.symm_apply_apply,mul_div_cancel₀ _ M.disk.cnz]

end ReciprocalSums.CrossPrime.Triad
end
