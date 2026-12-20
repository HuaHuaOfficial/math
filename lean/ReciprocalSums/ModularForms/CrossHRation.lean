import ReciprocalSums.ModularForms.CrossHOverflow
import ReciprocalSums.GaloisActions.CrossGOddPrice
import ReciprocalSums.LocalOperators.Ration

/-! Extraction of an actual quadratic character from a surviving two-torsion coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
namespace Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.CrossPrime.Triad.OddBound
open ReciprocalSums.Selmer (Γ Quad resGal)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Radial (phase silent_live zeta)
variable {K:Type} [Field K] [CharZero K] {α β:K} {n e k:ℕ}
    {s v:Γ K→ℕ} {p:ArithmeticFiber n} {Q:Lens p} {F:K→+*ℚ_[2]}
    {I:Set (Γ K)} {X Y:Tape α β (Q.raised k)}

theorem Strict.difference (hx:Strict α β s v I F (Q.raised k) e X)
    (hy:Strict α β s v I F (Q.raised k) e Y):
    Strict α β s v I F (Q.raised k) e (X-Y):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,fun g f x=>?_⟩
  · simp only [Pi.sub_apply,AddMonoidHom.sub_apply,smul_sub,hx.capped,hy.capped,sub_self]
  · filter_upwards [hx.continuousAt x g,hy.continuousAt x g] with f hf hf'
    simp only [Pi.sub_apply,AddMonoidHom.sub_apply,hf,hf']
  · rw [Pi.sub_apply,hx.outside g hg,hy.outside g hg,sub_self]
  · rw [Pi.sub_apply,hx.strict,hy.strict,sub_self]
  simp only [Pi.sub_apply,AddMonoidHom.sub_apply,hx.rule,hy.rule]
  rw [show ∀u w,Artin.act α β g (u-w)=Artin.act α β g u-Artin.act α β g w from fun u w=>map_sub (G5.CTSk.actHom (stable α β) g) u w]
  abel

theorem Strict.times (hx:Strict α β s v I F (Q.raised k) e X) (c:ℕ):
    Strict α β s v I F (Q.raised k) e (c • X):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,fun g f x=>?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,smul_comm,hx.capped,smul_zero]
  · exact (hx.continuousAt x g).mono fun f hf=>congrArg (c • ·) hf
  · rw [Pi.smul_apply,hx.outside g hg,smul_zero]
  · rw [Pi.smul_apply,hx.strict,smul_zero]
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hx.rule,smul_add]
  exact congrArg (c • X g x + ·) (map_nsmul (G5.CTSk.actHom (stable α β) g) c (X f (phase (Q.raised k) s v g*x))).symm

lemma Strict.pinpoint (hx:Strict α β s v I F (Q.raised k) e X)
    (hk:0<k) (hX:X≠0):
    ∃x:Q.space k,(∃g,X g x≠0) ∧ (∀g,(2:ℕ) • X g x=0) ∧
      ∀g f,X f (phase (Q.raised k) s v g*x)=X f x:=by
  have hu:∃a:ℕ,(2:Q.space k)∣(1+AdjoinRoot.root (Q.raised k))^(2^a:ℕ)-1:=by
    simpa only [pow_one] using (Q.turns hk 1).exists
  have hv:∃a:ℕ,(2:Q.space k)∣AdjoinRoot.of (Q.raised k) (zeta n)^(2^a:ℕ)-1:=by
    refine ⟨n+1,?_⟩
    rw [←map_pow,zeta,(character_primitive ℤ_[2] n).pow_eq_one,map_one,sub_self]
    exact dvd_zero _
  obtain ⟨x,hg,h₂,h⟩:=silent_live X hX hx.capped hu hv
  refine ⟨x,hg,h₂,fun g f=>?_⟩
  rw [phase,map_pow]
  exact h f _ _

theorem Strict.bit (hα:α≠0) (hm:β≠0) (hl:α≠β) (hx:Strict α β s v I F (Q.raised k) e X)
    (hk:0<k) (hX:X≠0):
    ∃φ:Quad K, (∀g∈I,φ g=1) ∧ (∀s,φ (resGal F s)=1) ∧
      (∃g,φ g≠1) ∧ ∀g,X g=0→φ g=1:=by
  obtain ⟨x,⟨σ,hσ⟩,h₂,hact⟩:=hx.pinpoint hk hX
  let w:Γ K→Vect α β 1:=fun g=>⟨X g x,by change (2:ℕ)^1 • X g x=0;rw [pow_one,h₂]⟩
  have ha (g f:Γ K):w (g*f)=w g+w f:=by
    apply Subtype.ext
    change X (g*f) x=X g x+X f x
    rw [hx.rule,hact]
    exact congrArg (X g x + ·) (geom_fixed_of_two hα hm hl (X f x)
      ((two_smul ℕ _).symm.trans (h₂ f)) g)
  letI:Module (ZMod 2) (Vect α β 1):=AddCommGroup.zmodModule
    (fun y=>by simpa only [pow_one] using (stop y))
  let B:=Module.Free.chooseBasis (ZMod 2) (Vect α β 1)
  have nz:∃j,B.repr (w σ) j≠0:=by
    by_contra! h
    apply hσ
    have hz:w σ=0:=B.repr.injective (by ext j;rw [h,map_zero];rfl)
    exact congrArg Subtype.val hz
  obtain ⟨j,hj⟩:=nz
  let c:Γ K→ZMod 2:=fun g=>B.repr (w g) j
  have hc:Loc c:=by
    intro g
    filter_upwards [hx.continuousAt x g] with f hf
    exact congrArg (fun y=>B.repr y j) (show w f=w g from Subtype.ext hf)
  have he (g f:Γ K):c (g*f)=c g+c f:=by
    simp only [c,ha,map_add,Finsupp.add_apply]
  let φ:=speak c hc he
  have ht (g:Γ K) (hg:X g=0):φ g=1:=by
    apply speak_zero
    have hh:w g=0:=Subtype.ext (by change X g x=0;rw [hg];rfl)
    change B.repr (w g) j=0
    rw [hh,map_zero];rfl
  refine ⟨φ,fun g hg=>ht g (hx.outside g hg),fun g=>ht _ (hx.strict _),⟨σ,?_⟩,ht⟩
  intro h
  have hh:=heard_one φ h
  change (ReciprocalSums.DescentCohomology.Tame.speaker.symm (ReciprocalSums.DescentCohomology.Tame.speaker (Multiplicative.ofAdd (c σ)))).toAdd=0 at hh
  rw [MulEquiv.symm_apply_apply] at hh
  exact hj hh

end Radial
end ReciprocalSums.CrossPrime.Triad

end
