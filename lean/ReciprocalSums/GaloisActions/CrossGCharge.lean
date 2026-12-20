import ReciprocalSums.GaloisActions.CrossGBraid
import ReciprocalSums.DescentConditions.CrossDChord

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {a:I→R} {a':I→W}
    {a₀ b₀:Γ ℚ} {D:I→Geom α β}
    {T:R→+*W} {M:Dial J R}

theorem weigh {Y:(Γ ℚ)→W→+Geom α β} (hy:Weave.Thread (cutGroup χ) a' b e Y) (u:W) :
    Weave.Thread (cutGroup χ) a' b e (fun x=>(Y x).comp (AddMonoidHom.mulLeft u)) := by
  refine ⟨fun x hx t=>hy.apt _ hx _,fun t=>hy.near (u*t),fun x hx y hy'=>?_⟩
  apply AddMonoidHom.ext
  intro t
  change Y (x*y) (u*t)=Y x (u*t)+G5.CTSk.act (stable α β) x (Y y (u*(a' (b x)*t)))
  rw [hy.law _ hx _ hy',AddMonoidHom.add_apply,Weave.step_at,mul_left_comm u]

/-- The scaled row is recovered by reading *the same* shift and
subtracting one global coboundary. -/
def ChargedLift (χ:Quad ℚ) (M:Dial J R) (a:I→R) (T:R→+*W) (b:(Γ ℚ)→I)
    (e C:ℕ) (D:I→Geom α β) (a₀ b₀:(Γ ℚ)) (δ:R) (Y:(Γ ℚ)→W→+Geom α β) : Prop :=
  ∃w:R→+Geom α β,(∀t,(2:ℕ)^e • w t=0) ∧ ∀g∈cutGroup χ,∀v:R,
    Y g (T v)=
      (∑j,(PadicInt.toZModPow e (M.coeff (v*(δ*a j)))).val •
        ((2:ℕ)^C • shiftedPair α β b (orient α β a₀ b₀ D) g j)) -
      (G5.CTSk.act (stable α β) g (w (a (-b g)*v))-w v)

lemma ChargedLift.prepaid {δ:R} {Y:(Γ ℚ)→W→+Geom α β}
    (hy:ChargedLift χ M a T b e C D a₀ b₀ δ Y) (x:R) :
    ChargedLift χ M a T b e C D a₀ b₀ (x*δ)
      (fun g=>(Y g).comp (AddMonoidHom.mulLeft (T x))) := by
  obtain ⟨w,hw,h⟩:=hy
  refine ⟨w.comp (AddMonoidHom.mulLeft x),fun t=>hw _,fun g hg v=>?_⟩
  have hm (x y:R) : AddMonoidHom.mulLeft x y=x*y := rfl
  have hm' (x y:W) : AddMonoidHom.mulLeft x y=x*y := rfl
  simp only [AddMonoidHom.comp_apply,hm,hm',←map_mul T,h g hg]
  rw [mul_left_comm x (a (-b g))]
  simp only [show ∀j,(x*v)*(δ*a j)=v*(x*δ*a j) from fun j=>by ring]


end ReciprocalSums.CrossPrime.Triad.Braid
end
