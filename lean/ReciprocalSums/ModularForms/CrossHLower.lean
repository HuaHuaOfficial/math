import ReciprocalSums.ModularForms.CrossHRotate
import ReciprocalSums.PrincipalSeries.Turn

/-! Dossier reduction with unchanged divisions and address. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand)
open ReciprocalSums.Frobenius Filter ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Braid (shrink_digit)
open ReciprocalSums.CrossPrime.Triad.Shore (FiniteLine)
variable {χ:Quad ℚ} {α β:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom α β}
    {T:R→+*W} {M:Dial J R}

variable {d:ℕ} {B:I→Geom (α:k₂) (β:k₂)}
  {g:cutGroup χ→R→+Geom α β}
theorem normalize_shift (r:ℕ) (g:GI) (j:I) :
    shiftedPair α β b (orient α β a₀ b₀ (fun j=>r • D j)) g j =
      r • shiftedPair α β b (orient α β a₀ b₀ D) g j := by
  let φ : GI → Geom α β →+ Geom α β := fun x => G5.CTSk.actHom (stable α β) x
  change φ g (φ (a₀⁻¹*b₀) (r • D (-(j+b g)))) - φ (a₀⁻¹*b₀) (r • D (-j)) =
    r • (φ g (φ (a₀⁻¹*b₀) (D (-(j+b g)))) - φ (a₀⁻¹*b₀) (D (-j)))
  rw [map_nsmul,map_nsmul,map_nsmul]
  rw [nsmul_sub]

theorem Dossier.lower (h:Dossier χ M a b e b₀ b₂ B g)
    (hmv:Motion (cutGroup χ) b) (hanti:Reflects χ b) (hs:χ b₀≠χ b₂)
    (hd:d≤e) : Dossier χ M a b d b₀ b₂ B ((2:ℕ)^(e-d) • g) := by
  obtain ⟨P,D,hD,hP,hB,hg⟩:=h
  let D' : I→Geom α β:=fun j=>(2:ℕ)^(e-d) • D j
  have hD' (j:I) : (2:ℕ)^d • D' j=P j := by
    dsimp only [D']
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hd,hD]
  have ht:=cross_orient hmv hanti hs hD' hP
  refine ⟨P,D',hD',hP,hB,fun x t=>?_⟩
  change (2:ℕ)^(e-d) • g x t=_
  rw [hg,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [smul_comm,←shrink_digit (ht.apt _ x.property j) hd]
  exact congrArg (fun y:Geom α β=>(PadicInt.toZModPow e (M.coeff (t*a j))).val • y)
    (normalize_shift (D:=D) (b:=-b) (a₀:=b₂) (b₀:=b₀) (2^(e-d)) x.val j).symm

theorem Dossier.brings (h:Dossier χ M a b e b₀ b₂ B g)
    (hmv:Motion (cutGroup χ) b) (hanti:Reflects χ b)
    (hb:χ b₀=χ a₀) (hs:χ a₀≠χ b₂)
    (hP:∀i,T (a i)=a' i) (C:ℕ) (δ:O)
    {μ:cutGroup χ→R} (hμ:∀x:cutGroup χ,μ x=a (b x.val))
    (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom α β}
    (hv:FiniteLine e (T ∘ μ) v)
    (hf:∀x:cutGroup χ,∀t:R,v x (T t)=
      g x (δ • t) - (move α β x (w (μ x*t))-w t)) :
    ∃P D:I→Geom α β,(∀j,(2:ℕ)^e • D j=P j) ∧
      (∀x∈cutGroup χ,∀j,G5.CTSk.act (stable α β) x (P j)=P (j+b x)) ∧ B=branchAt α β b₀ ∘ P ∧
      ∃Y:GI→W→+Geom α β, Weave.Thread (cutGroup χ) a' (-b) e Y ∧
        ChargedLift χ M a T b e C D a₀ b₀ (algebraMap O R δ) Y := by
  obtain ⟨P,D,hD,hR,hB,hg⟩:=h
  have hQ:T ∘ μ=fun x:cutGroup χ=>a' (b x.val):=by
    funext x
    rw [Function.comp_apply,hμ,hP]
  rw [hQ] at hv
  refine ⟨P,D,hD,hR,hB,make_lift hanti hs hP M C _ w hw hv ?_⟩
  intro x t
  rw [hf,hμ,hg]
  congr 1
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [Algebra.smul_def,mul_comm (algebraMap O R δ),mul_assoc]

end Braid
end ReciprocalSums.CrossPrime.Triad

end
