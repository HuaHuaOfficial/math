import DotsCrossMSweep
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Shore
open DotsCurve DotsCurve.Center DotsCurve.Evaluation DotsCurve.TateImage
open DotsCurve.Derivative DotsCurve.Inert DotsCurve.Horizontal
open DotsCurve.Derivative.Distribution.Fixed (representative repr_val)
open AstraSelmer G5.AstraTate G5.AstraShear Filter Matrix
open DotsCurve.Tower.Binary.Port DotsLift.CrossPrime.Triad.Radial DotsCT.Pass G5.AstraFrob AstraRay
open DotsCT.Movement DotsCT.Braid DotsCurve.Tower AstraResidual DotsCT.Tame
open DotsWeil DotsWeil.Moving G5.AstraOnePlace DotsCT.Pass.Lens
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {I J:Type} [Fintype J] {u:Ultrafilter I} {m₀ m₁:ℚ}
    {n k r:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} (U:Axes (Geom m₀ m₁))
    {F:cutField χ→+*ℚ_[2]} {s v:Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem square_minus (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁) (x:Γ ℚ)
    (e:ℕ) (P:Geom m₀ m₁) (ht:(2:ℕ)^e • P=0) (hx:G5.CTSk.act (stable m₀ m₁) (x*x) P= -P):
    P+P=0:=by
  induction e generalizing P with
  | zero =>
    simp only [pow_zero,one_smul] at ht
    rw [ht,add_zero]
  | succ e ih =>
    have h₂:(2:ℕ)^e • (P+P)=0:=by
      rw [←two_nsmul,←mul_smul,←pow_succ,ht]
    have h₄:=ih (P+P) h₂ (by
      change G5.CTSk.actHom (stable m₀ m₁) (x*x) (P+P)=_
      rw [map_add,show G5.CTSk.actHom (stable m₀ m₁) (x*x) P= -P from hx];abel)
    have h₁:=geom_fixed_of_two hα hm hl (P+P) h₄ x
    have hδ:G5.CTSk.act (stable m₀ m₁) x P-P+(G5.CTSk.act (stable m₀ m₁) x P-P)=0:=by
      rw [sub_add_sub_comm]
      change G5.CTSk.actHom (stable m₀ m₁) x P+G5.CTSk.actHom (stable m₀ m₁) x P-(P+P)=0
      rw [←map_add]
      exact sub_eq_zero.mpr h₁
    have hs:=geom_fixed_of_two hα hm hl (G5.CTSk.act (stable m₀ m₁) x P-P) hδ x
    change G5.CTSk.actHom (stable m₀ m₁) x (G5.CTSk.act (stable m₀ m₁) x P-P)=G5.CTSk.act (stable m₀ m₁) x P-P at hs
    rw [map_sub] at hs
    change G5.CTSk.act (stable m₀ m₁) x (G5.CTSk.act (stable m₀ m₁) x P)-G5.CTSk.act (stable m₀ m₁) x P=G5.CTSk.act (stable m₀ m₁) x P-P at hs
    rw [←G5.CTSk.act_mul,hx] at hs
    have hh:G5.CTSk.act (stable m₀ m₁) x P+G5.CTSk.act (stable m₀ m₁) x P=0:=by
      calc
        _=(G5.CTSk.act (stable m₀ m₁) x P-P)-(-P-G5.CTSk.act (stable m₀ m₁) x P):=by abel
        _=0:=sub_eq_zero.mpr hs.symm
    change G5.CTSk.actHom (stable m₀ m₁) x (P+P)=P+P at h₁
    rw [map_add] at h₁
    exact h₁.symm.trans hh

theorem square_kernel (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁) (x:I→cutGroup χ) (z:DotsCurve.Evaluation.V O)
    (hx:TateImage.limit u (overCut U χ) (x*x) *ᵥ z= -z):z=0:=by
  have hz:z+z=0:=by
    apply slot_ext U
    intro e
    obtain ⟨j,hj⟩:=(slot_motion (u:=u) U e (x*x) z).exists
    rw [hx,map_neg] at hj
    rw [map_add,map_zero]
    exact square_minus hα hm hl (x j).val e _ (slot_tors U e z) hj.symm
  funext j
  have h:(2:O)*z j=0:=by rw [two_mul];exact congrFun hz j
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem real_square (he:AstraRay.Intertwines i ρ) (F:cutField χ→+*ℚ_[2]) (hn:1≤n)
    (hθ:Visible (cutGroup χ) S θ) (ho:¬2∣r) {y:cutGroup χ} (hy:Signed r y ψ)
    (w:Oˣ) (k:ℕ) (Q:Lens p)
    (hphase:∀g∈cutGroup χ,Q.unbeam w k (height r) (roll θ r ψ w n g)=
      DotsCT.Radial.phase (Q.raised k) s v (A.pull g)):
    ∃x:cutGroup χ,(∃g:Γ ℚ_[2],A.pull (x*x).val=resGal F g) ∧
      DotsCT.Radial.phase (Q.raised k) s v (A.pull (x*x).val)= -1:=by
  obtain ⟨b,hb⟩:=align i F
  obtain ⟨f,x,hx,h₁,h₂⟩:=half_two b⁻¹ hθ ho hy hn
  have heq:atVertex 2 b⁻¹ (f*f)=(x*x).val:=by rw [map_mul,hx];rfl
  refine ⟨x,⟨f*f,?_⟩,?_⟩
  · rw [←heq]
    exact hb.at_return A he (f*f)
  rw [←hphase _ (x*x).property]
  have h₂':ψ (x*x)=1:=by rw [map_mul,h₂,one_mul]
  have ht:roll θ r ψ w n (x*x).val=(2^n,0):=by
    apply Prod.ext
    · rw [roll_first w n _ (x*x).property,show Clock.phase θ n (x*x).val=2^n from
        heq ▸ h₁,unit_middle]
    · rw [roll_second w n _ (x*x) rfl,h₂']
      rfl
  rw [ht,unbeam_mid]

variable {B:Module.Basis J O (Q.space k)}
    {L W:I→Γ (cutField χ)→ℕ} {q:I→ℕ}
    {η:∀j,cutGroup χ→*Digit (height (q j))}

theorem half_witness (he:AstraRay.Intertwines i ρ) (F:cutField χ→+*ℚ_[2]) (hn:1≤n)
    (hθ:Visible (cutGroup χ) S θ) (w:Oˣ)
    (h:∀ᶠj in (u:Filter I), ¬2∣q j ∧ (∃y:cutGroup χ,Signed (q j) y (η j)) ∧
      ∀g∈cutGroup χ,Q.unbeam w k (height (q j)) (roll θ (q j) (η j) w n g)=
      DotsCT.Radial.phase (Q.raised k) (L j) (W j) (A.pull g))
    (B:Module.Basis J O (Q.space k)):
    ∃x:I→cutGroup χ,x*x∈strictSet A u F ∧ symbol A B u L W (x*x)= -1:=by
  let P (j:I) (x:cutGroup χ):Prop:=
    (∃g:Γ ℚ_[2],A.pull (x*x).val=resGal F g) ∧
    DotsCT.Radial.phase (Q.raised k) (L j) (W j) (A.pull (x*x).val)= -1
  have hh:∀ᶠj in (u:Filter I),∃x,P j x:=by
    filter_upwards [h] with j hj
    obtain ⟨ho,⟨y,hy⟩,hz⟩:=hj
    exact real_square A he F hn hθ ho hy w k Q hz
  have hx (j:I):∃x,(∃y,P j y)→P j x:=by
    by_cases hj:∃x,P j x
    · exact ⟨hj.choose,fun _=>hj.choose_spec⟩
    exact ⟨1,fun h=>False.elim (hj h)⟩
  choose x hx' using hx
  refine ⟨x,hh.mono fun j hj=>(hx' j hj).1,?_⟩
  unfold symbol
  refine Near.unique B (near_anchor B u _) ?_
  intro e
  filter_upwards [hh] with j hj
  change (2:Q.space k)^e∣DotsCT.Radial.phase (Q.raised k) (L j) (W j)
    (A.pull (x j*x j).val)-(-1)
  rw [(hx' j hj).2,sub_self]
  exact dvd_zero _

theorem strict_kernel {R:Type} [CommRing R] [Algebra O R]
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)} {f:World χ I R→DotsCurve.Evaluation.V O}
    (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁) (hz:∃x:I→cutGroup χ,x*x∈N ∧ lam0 (x*x)= -1)
    (hf:f∈envelope U u lam0 N) (w:R→+DotsCurve.Evaluation.V O)
    (hb:∀x v,f (x,v)=TateImage.limit u (overCut U χ) x *ᵥ w (lam0 x*v)-w v):
    f=0:=by
  obtain ⟨x,hx,he⟩:=hz
  have hw (v:R):w v=0:=by
    have h:=hb (x*x) v
    rw [hf.2.2 _ hx v,he,neg_one_mul,map_neg,Matrix.mulVec_neg] at h
    exact square_kernel U hα hm hl x _ (by simpa only [neg_neg] using congrArg Neg.neg (sub_eq_zero.mp h.symm))
  funext a
  rcases a with ⟨y,v⟩
  rw [hb,hw,hw,Matrix.mulVec_zero,sub_zero]
  rfl






end DotsLift.CrossPrime.Triad.Shore
end

#print axioms DotsLift.CrossPrime.Triad.Shore.square_minus
#print axioms DotsLift.CrossPrime.Triad.Shore.square_kernel
#print axioms DotsLift.CrossPrime.Triad.Shore.half_witness
#print axioms DotsLift.CrossPrime.Triad.Shore.strict_kernel
