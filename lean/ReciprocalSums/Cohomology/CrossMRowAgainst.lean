import ReciprocalSums.DescentConditions.CrossDChord
import ReciprocalSums.PrincipalSeries.Mirror
import ReciprocalSums.Cohomology.CrossMSlot

/-! Reverse the second genuine row.  The same inertial place can be kept by taking
the auxiliary Frobenius itself as conjugator.  No coordinate reversal is imposed
on an arbitrary additive row; the sign change is in the address action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Quad)
open ReciprocalSums.Frobenius (GI)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open Filter
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {I R:Type} [AddCommGroup I] [CommRing R] [Algebra O R]
    {χ:Quad ℚ} {α β:ℚ} {Y:GI→R→+Geom α β} {a:I→R} {b:GI→I} {e:ℕ} {γ:GI}

def against (γ:GI) (Y:GI→R→+Geom α β) (g:GI) : R→+Geom α β :=
  (G5.CTSk.actHom (stable α β) γ⁻¹).comp (Y (γ*g*γ⁻¹))

theorem against_at (γ:GI) (Y:GI→R→+Geom α β) (g:GI) (v:R) :
    against γ Y g v = G5.CTSk.act (stable α β) γ⁻¹ (Y (γ*g*γ⁻¹) v) := rfl

theorem Thread.negative_at (hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ b) (hγ:γ∉cutGroup χ)
    (hy:Thread (cutGroup χ) a b e Y) :
    Thread (cutGroup χ) a (-b) e (against γ Y) := by
  have hconj (x:GI) (hx:x∈cutGroup χ) : γ*x*γ⁻¹∈cutGroup χ := by
    change χ (γ*x*γ⁻¹)=1
    rw [map_mul,map_mul,map_inv,show χ x=1 from hx,mul_one,mul_inv_cancel]
  refine ⟨fun g hg v=>?_,fun v g=>?_,fun g hg f hf=>?_⟩
  · change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) γ⁻¹) _=0
    rw [←map_nsmul,hy.apt _ (hconj g hg),map_zero]
  · have hc:Continuous (fun g:GI=>γ*g*γ⁻¹):=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (((hy.near v).pre hc) g).mono fun _ h=>congrArg (G5.CTSk.act (stable α β) γ⁻¹) h
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoidHom.add_apply,step_at,against_at,against_at,against_at,
    show γ*(g*f)*γ⁻¹=(γ*g*γ⁻¹)*(γ*f*γ⁻¹) by group,
    hy.law _ (hconj g hg) _ (hconj f hf),AddMonoidHom.add_apply,step_at,
    hanti γ hγ g hg,Pi.neg_apply,G5.CTSk.act_add,←G5.CTSk.act_mul,←G5.CTSk.act_mul,
    show γ⁻¹*(γ*g*γ⁻¹)=g*γ⁻¹ by group]

def shiftBy (v:R) (Y:GI→R→+Geom α β) (g:GI) : R→+Geom α β :=
  (Y g).comp (AddMonoidHom.mulLeft v)

theorem shiftBy_at (v:R) (Y:GI→R→+Geom α β) (g:GI) (w:R) :
    shiftBy v Y g w=Y g (v*w) := rfl

theorem Thread.translated (hy:Thread (cutGroup χ) a b e Y) (v:R) :
    Thread (cutGroup χ) a b e (shiftBy v Y) := by
  refine ⟨fun g hg j=>hy.apt g hg (v*j),fun j=>hy.near (v*j),fun g hg f hf=>?_⟩
  apply AddMonoidHom.ext
  intro j
  rw [shiftBy_at,hy.law g hg f hf,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
    step_at,step_at,shiftBy_at,shiftBy_at,mul_left_comm v]

theorem Thread.multiplied (hy:Thread (cutGroup χ) a b e Y) (r:ℕ) :
    Thread (cutGroup χ) a b e (r • Y) := by
  refine ⟨fun g hg v=>?_,fun v g=>?_,fun g hg f hf=>?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,smul_comm,hy.apt g hg,nsmul_zero]
  · simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply]
    exact (hy.near v g).mono fun _ h=>congrArg (r • ·) h
  apply AddMonoidHom.ext
  intro v
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hy.law g hg f hf,
    AddMonoidHom.add_apply,step_at,nsmul_add]
  exact congrArg (r • Y g v + ·) (map_nsmul (G5.CTSk.actHom (stable α β) g) r _).symm

end ReciprocalSums.CrossPrime.Triad.Weave
end

/-! The alternating determinant is in the actual axes of the original Tate
tower.  A product-one statement at every precision eliminates the exact
integral determinant sum, without a floor on the height of a root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Ω)
open ReciprocalSums.TateModule (Axes)
open Finset
open scoped Classical
local notation "O" => ℤ_[2]
local notation "P" => (Fin 2 → O)
variable {α β:ℚ} (hα:α≠0) (hm:β≠0) (hl:α≠β) (U:Axes (Geom α β)) (e:ℕ)

private def toneAt : P →+ P →+ Additive ((Ω ℚ)ˣ) :=
  AddMonoidHom.mk' (fun (x:P)=>AddMonoidHom.mk'
    (fun (y:P)=>Additive.ofMul (pairing hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e x) (ReciprocalSums.CrossPrime.Triad.Shore.slot U e y)))
    (by
      intro y z
      rw [map_add,bi_right hα hm hl (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _) (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _) (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _)]
      rfl))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change Additive.ofMul (pairing hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e (x+y)) (ReciprocalSums.CrossPrime.Triad.Shore.slot U e z))=_
      rw [map_add,bi_left hα hm hl (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _) (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _) (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e _)]
      rfl)

private theorem move_arg (x y:P) (a:O) :
    toneAt hα hm hl U e x (a • y)=(PadicInt.toZModPow e a).val • toneAt hα hm hl U e x y := by
  rw [← map_nsmul]
  change Additive.ofMul (pairing hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e x) (ReciprocalSums.CrossPrime.Triad.Shore.slot U e (a • y))) =
    Additive.ofMul (pairing hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e x) (ReciprocalSums.CrossPrime.Triad.Shore.slot U e ((PadicInt.toZModPow e a).val • y)))
  rw [scalar (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e),map_nsmul]

private theorem swap_arg (x y:P) :
    toneAt hα hm hl U e x y= -toneAt hα hm hl U e y x :=
  congrArg Additive.ofMul (pairing_flip hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e x) (ReciprocalSums.CrossPrime.Triad.Shore.slot U e y))

private theorem pull_arg (x y:P) (a b:O) :
    toneAt hα hm hl U e (a • x) (b • y)=toneAt hα hm hl U e ((a*b) • x) y := by
  have aux (z : Additive ((Ω ℚ)ˣ)) (n:ℕ) : n • (-z) = -(n • z) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,ih,succ_nsmul,neg_add_rev,add_comm]
  rw [mul_comm a b,mul_smul,move_arg,swap_arg _ _ _ _ _ (b • (a • x)),move_arg,
    swap_arg _ _ _ _ _ y,aux,neg_neg]

private theorem atop (x:P) (a b:O) :
    toneAt hα hm hl U e (a • x) (b • x)=0 := by
  have h:toneAt hα hm hl U e x x=0 :=
    congrArg Additive.ofMul (pairing_self hα hm hl e (ReciprocalSums.CrossPrime.Triad.Shore.slot U e x))
  rw [pull_arg,swap_arg,move_arg,h,nsmul_zero,neg_zero]

private def firstVec : P := ![1,0]
private def secondVec : P := ![0,1]
private def wedgeValue : O →+ Additive ((Ω ℚ)ˣ) :=
  AddMonoidHom.mk' (fun a=>toneAt hα hm hl U e (a • firstVec) secondVec)
    (by intro a b;rw [add_smul,map_add,AddMonoidHom.add_apply])

private theorem coordinatesAt (x:P) : x 0 • firstVec+x 1 • secondVec=x := by
  funext i
  fin_cases i <;> simp [firstVec,secondVec]

private theorem tone_wedge (x y:P) :
    toneAt hα hm hl U e x y = wedgeValue hα hm hl U e (x 0*y 1-x 1*y 0) := by
  conv_lhs => rw [← coordinatesAt x,← coordinatesAt y]
  rw [map_add (toneAt hα hm hl U e),AddMonoidHom.add_apply,map_add,map_add,atop,atop,zero_add,add_zero,
    swap_arg _ _ _ _ _ (x 1 • secondVec),pull_arg,pull_arg,mul_comm (y 0) (x 1),
    map_sub,sub_eq_add_neg] <;> rfl

private theorem point_vanish (d:O) (hd:wedgeValue hα hm hl U e d=0) :
    ReciprocalSums.CrossPrime.Triad.Shore.slot U e (d • firstVec)=0 := by
  by_contra hn
  obtain ⟨Q,hq,hv⟩:=separate hα hm hl (ReciprocalSums.CrossPrime.Triad.Shore.slot_tors U e (d • firstVec)) hn
  let y:P := fun j=>(ReciprocalSums.EllipticCurves.Inert.integral U e Q j:O)
  have he:ReciprocalSums.CrossPrime.Triad.Shore.slot U e y=Q := by
    unfold y
    rw [ReciprocalSums.CrossPrime.Triad.Shore.slot_step U (le_refl e) hq,Nat.sub_self,pow_zero,one_smul]
  have h : toneAt hα hm hl U e (d • firstVec) y=0 := by
    rw [← coordinatesAt y,map_add,atop,zero_add,move_arg]
    change (PadicInt.toZModPow e (y 1)).val • wedgeValue hα hm hl U e d=0
    rw [hd,nsmul_zero]
  apply hv
  rw [←he]
  exact congrArg Additive.toMul h

variable {J:Type} [Fintype J]
theorem exact_wedge (x y:J→P)
    (h:∀b:ℕ,(∏j,pairing hα hm hl b (ReciprocalSums.CrossPrime.Triad.Shore.slot U b (x j)) (ReciprocalSums.CrossPrime.Triad.Shore.slot U b (y j)))=1) :
    (∑j,(x j 0*y j 1-x j 1*y j 0))=0 := by
  let d:O := ∑j,(x j 0*y j 1-x j 1*y j 0)
  have wz (b:ℕ):wedgeValue hα hm hl U b d=0 := by
    unfold d
    rw [map_sum]
    simp only [←tone_wedge]
    apply Additive.toMul.injective
    rw [toMul_sum]
    exact h b
  have he : d • firstVec=0 := by
    apply ReciprocalSums.CrossPrime.Triad.Shore.slot_ext U
    intro b
    rw [map_zero,point_vanish hα hm hl U b d (wz b)]
  have h₀ := congrFun he 0
  simpa only [Pi.smul_apply,smul_eq_mul,show firstVec 0=1 from rfl,mul_one,Pi.zero_apply] using h₀

end ReciprocalSums.CrossPrime.Triad.Weave
end
