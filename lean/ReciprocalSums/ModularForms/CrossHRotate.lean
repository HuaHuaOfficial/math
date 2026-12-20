import ReciprocalSums.Cohomology.CrossMFall
import ReciprocalSums.GaloisActions.CrossGCharge
import ReciprocalSums.Cohomology.CrossMMirror
import ReciprocalSums.PrincipalSeries.Turn

/-! Recover one opposite finite row at all Galois elements. -/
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
open ReciprocalSums.CrossPrime.Triad.Shore (FiniteLine)
variable {χ:Quad ℚ} {α β:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom α β}
    {T:R→+*W} {M:Dial J R}

def spread (v:cutGroup χ→W→+Geom α β) (x:GI) : W→+Geom α β :=
  if h:x∈cutGroup χ then v ⟨x,h⟩ else 0

lemma spread_val (v:cutGroup χ→W→+Geom α β) (x:GI) (hx:x∈cutGroup χ) :
    spread v x=v ⟨x,hx⟩:=dif_pos hx

theorem expand_line {v:cutGroup χ→W→+Geom α β}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v) :
    Weave.Thread (cutGroup χ) a' b e (spread v) := by
  refine ⟨fun x hx t=>?_,fun t x=>?_,fun x hx y hy=>?_⟩
  · rw [spread_val v x hx]
    exact hv.cap _ _
  · by_cases hx:x∈cutGroup χ
    · have hh:∀ᶠ z:GI in 𝓝[(cutGroup χ:Set GI)] x,spread v z t=spread v x t := by
        apply (eventually_nhds_subtype_iff (cutGroup χ:Set GI) ⟨x,hx⟩
          (fun z=>spread v z t=spread v x t)).mp
        filter_upwards [hv.near t ⟨x,hx⟩] with z hz
        rw [spread_val _ _ z.property,spread_val _ _ hx]
        exact hz
      rwa [nhdsWithin_eq_nhds.mpr ((ReciprocalSums.EllipticCurves.Center.cut_open χ).mem_nhds hx)] at hh
    · have ho:=((cutGroup χ).isClosed_of_isOpen (ReciprocalSums.EllipticCurves.Center.cut_open χ)).isOpen_compl
      filter_upwards [ho.mem_nhds hx] with z hz
      simp only [spread,dif_neg hx,dif_neg (show z∉cutGroup χ from hz)]
  · rw [spread_val v _ ((cutGroup χ).mul_mem hx hy),spread_val v x hx,spread_val v y hy]
    exact AddMonoidHom.ext fun t=>hv.law ⟨x,hx⟩ ⟨y,hy⟩ t

theorem reverse_shift (hanti:Reflects χ b) (hs:χ a₀≠χ b₂)
    (x:GI) (hx:x∈cutGroup χ) (j:I) :
    let τ:=b₂⁻¹*a₀
    G5.CTSk.act (stable α β) τ⁻¹ (shiftedPair α β (-b) (orient α β b₂ b₀ D) (τ*x*τ⁻¹) j)=
      shiftedPair α β b (orient α β a₀ b₀ D) x j := by
  intro τ
  have ht:τ∉cutGroup χ:=by
    intro he
    change χ (b₂⁻¹*a₀)=1 at he
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact hs he.symm
  rw [shiftedPair,Pi.neg_apply,hanti τ ht x hx,neg_neg,shiftedPair]
  change G5.CTSk.actHom (stable α β) τ⁻¹ (_-_) = _
  rw [map_sub]
  change G5.CTSk.act (stable α β) τ⁻¹ (G5.CTSk.act (stable α β) _ (G5.CTSk.act (stable α β) _ _)) - G5.CTSk.act (stable α β) τ⁻¹ (G5.CTSk.act (stable α β) _ _) =
    G5.CTSk.act (stable α β) x (G5.CTSk.act (stable α β) _ _) - G5.CTSk.act (stable α β) _ _
  rw [←G5.CTSk.act_mul,←G5.CTSk.act_mul,←G5.CTSk.act_mul,←G5.CTSk.act_mul,
    show τ⁻¹*(τ*x*τ⁻¹)*(b₂⁻¹*b₀)=x*(a₀⁻¹*b₀) by dsimp [τ]; group,
    show τ⁻¹*(b₂⁻¹*b₀)=a₀⁻¹*b₀ by dsimp [τ]; group]

def rotateLine (τ:GI) (C:ℕ) (v:cutGroup χ→W→+Geom α β) (g:cutGroup χ) : W→+Geom α β :=
  (2:ℕ)^C • ((G5.CTSk.actHom (stable α β) τ⁻¹).comp (v (ReciprocalSums.EllipticCurves.TateImage.reflect χ τ g)))

lemma rotateLine_apply (τ:GI) (C:ℕ) (v:cutGroup χ→W→+Geom α β)
    (g:cutGroup χ) (t:W) :
    rotateLine τ C v g t=(2:ℕ)^C • G5.CTSk.act (stable α β) τ⁻¹ (v (ReciprocalSums.EllipticCurves.TateImage.reflect χ τ g) t):=rfl

theorem rotated {τ:GI} (ht:τ∉cutGroup χ) (hanti:Reflects χ b)
    {v:cutGroup χ→W→+Geom α β}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v) :
    FiniteLine e (fun x:cutGroup χ=>a' ((-b) x.val)) (rotateLine τ C v) := by
  constructor
  · intro t
    have hc:Continuous (ReciprocalSums.EllipticCurves.TateImage.reflect χ τ) := by
      apply Continuous.subtype_mk
      change Continuous (fun g:cutGroup χ=>(ReciprocalSums.EllipticCurves.TateImage.reflect χ τ g).val)
      simp only [ReciprocalSums.EllipticCurves.TateImage.reflect_val]
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    intro g
    filter_upwards [(hv.near t).pre hc g] with x hx
    rw [rotateLine_apply,rotateLine_apply]
    exact congrArg (fun z=>(2:ℕ)^C • G5.CTSk.act (stable α β) τ⁻¹ z) hx
  · intro x t
    rw [rotateLine_apply,smul_comm]
    change (2:ℕ)^C • ((2:ℕ)^e • G5.CTSk.actHom (stable α β) τ⁻¹ _) = _
    rw [←map_nsmul,hv.cap,map_zero,nsmul_zero]
  · intro g f t
    rw [rotateLine_apply,rotateLine_apply,rotateLine_apply,map_mul,hv.law]
    simp only [ReciprocalSums.EllipticCurves.TateImage.reflect_val,Pi.neg_apply,hanti τ ht _ g.property]
    let φ : Geom α β →+ Geom α β := G5.CTSk.actHom (stable α β) τ⁻¹
    change (2:ℕ)^C • φ (_ + G5.CTSk.act (stable α β) (τ*g.val*τ⁻¹) _) =
      _ + move α β g ((2:ℕ)^C • G5.CTSk.act (stable α β) τ⁻¹ _)
    rw [map_add]
    rw [nsmul_add,map_nsmul]
    congr 2
    change G5.CTSk.act (stable α β) τ⁻¹ (G5.CTSk.act (stable α β) (τ*g.val*τ⁻¹) _) = G5.CTSk.act (stable α β) g.val (G5.CTSk.act (stable α β) τ⁻¹ _)
    rw [←G5.CTSk.act_mul,←G5.CTSk.act_mul,show τ⁻¹*(τ*g.val*τ⁻¹)=g.val*τ⁻¹ by group]

/-- The exact preimage row comes from one and the same collection of
division points, not from a new source term. -/
theorem make_lift (hanti:Reflects χ b) (hs:χ a₀≠χ b₂)
    (hP:∀i,T (a i)=a' i) (M:Dial J R) (C:ℕ)
    (δ:R) (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom α β}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v)
    (hf:∀g:cutGroup χ,∀t:R,v g (T t)=
      (∑j,(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
        shiftedPair α β (-b) (orient α β b₂ b₀ D) g.val j) -
      (G5.CTSk.act (stable α β) g.val (w (a (b g.val)*t))-w t)) :
    ∃Y:GI→W→+Geom α β, Weave.Thread (cutGroup χ) a' (-b) e Y ∧
      ChargedLift χ M a T b e C D a₀ b₀ δ Y := by
  let τ:=b₂⁻¹*a₀
  have ht:τ∉cutGroup χ:=by
    intro he
    change χ (b₂⁻¹*a₀)=1 at he
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact hs he.symm
  let w':R→+Geom α β:=(2:ℕ)^C • ((G5.CTSk.actHom (stable α β) τ⁻¹).comp w)
  refine ⟨spread (rotateLine τ C v),expand_line (rotated ht hanti hv),w',?_,?_⟩
  · intro t
    change (2:ℕ)^e • ((2:ℕ)^C • G5.CTSk.actHom (stable α β) τ⁻¹ (w t))=0
    rw [smul_comm,←map_nsmul,hw,map_zero,nsmul_zero]
  intro g hg t
  rw [spread_val _ g hg,rotateLine_apply,hf,ReciprocalSums.EllipticCurves.TateImage.reflect_val,hanti τ ht g hg]
  let φ : Geom α β →+ Geom α β := G5.CTSk.actHom (stable α β) τ⁻¹
  change (2:ℕ)^C • φ ((∑j,_) -
    (G5.CTSk.act (stable α β) (τ*g*τ⁻¹) (w (a (-b g)*t))-w t)) = _
  rw [map_sub,map_sum,map_sub]
  rw [nsmul_sub,Finset.smul_sum,nsmul_sub]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    erw [map_nsmul,smul_comm]
    exact congrArg (fun z=>(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
      ((2:ℕ)^C • z)) (reverse_shift (D:=D) (b₀:=b₀) hanti hs g hg j)
  · change (2:ℕ)^C • G5.CTSk.act (stable α β) τ⁻¹ (G5.CTSk.act (stable α β) (τ*g*τ⁻¹) _) - _ =
      G5.CTSk.actHom (stable α β) g ((2:ℕ)^C • G5.CTSk.act (stable α β) τ⁻¹ _) - _
    rw [map_nsmul]
    change _ = (2:ℕ)^C • G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) τ⁻¹ _) - _
    rw [←G5.CTSk.act_mul,←G5.CTSk.act_mul,show τ⁻¹*(τ*g*τ⁻¹)=g*τ⁻¹ by group]
    rfl

end Braid
end ReciprocalSums.CrossPrime.Triad

end
