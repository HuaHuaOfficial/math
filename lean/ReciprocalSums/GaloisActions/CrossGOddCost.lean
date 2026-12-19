import ReciprocalSums.GaloisActions.CrossGOddTurn

/-! Inertia division on the genuine split cubic at every fixed odd place.
The original unramified quotient is used to bound the annular grid; the
ramified sign subgroup is used only to divide in the Legendre chart.
Tracing back to inertia costs one additional factor of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.CrossPrime.Triad.Odd
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open G5.CTSk (act actHom)
open ReciprocalSums.EllipticCurves.Tower.Binary.Odd (gate gate_flip chart_cost cut Gentle)
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open Ideal NumberField MulAction
open scoped Pointwise Classical
variable {p:ℕ} [hp:Fact p.Prime] {α β:ℚ_[p]}

private theorem extract {A:Type} [AddCommGroup A] (D R:A) (e c:ℕ)
    (he:(2:ℕ)^e • R=(2:ℕ)^c • ((2:ℕ)^e • D)) :
    (2:ℕ)^e • ((2:ℕ)^c • D-R)=0 := by
  rw [smul_sub,he,smul_comm,sub_self]

private theorem residual {A:Type} [AddCommGroup A] (f:A→+A) (D R:A) (c:ℕ)
    (he:f R=R) :
    f ((2:ℕ)^c • D-R)-((2:ℕ)^c • D-R)=(2:ℕ)^c • (f D-D) := by
  rw [map_sub,map_nsmul,he,smul_sub]
  abel

theorem inertia_cost (ho:p≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∃k:ℕ,∀(b:GI)(Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
      (i:AA→+*(PadicAlgCl p)),Branch p b Q i→
    ∀{B:Type} [Group B] [Finite B] {h:ℕ}(w:(Γ ℚ_[p])→*B),Nat.card B=2^h→
      (∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→w g=1)→∀(e:ℕ)(D:Geom α β),
      (∀g:(Γ ℚ_[p]),w g=1→act (stable α β) g ((2:ℕ)^e • D)=(2:ℕ)^e • D)→
      ∃T:Geom α β,(2:ℕ)^e • T=0 ∧ ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→
        act (stable α β) g T-T=(2:ℕ)^k • (act (stable α β) g D-D):=by
  let m:=β/α
  have h₀:m≠0:=div_ne_zero hm hα
  have h₁:m≠1:=mt ((div_eq_one_iff_eq hα).mp) hl.symm
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] α) (show 0<(2:ℕ) by decide)
  have hn:u≠0:=by
    intro he
    rw [he,zero_pow (by decide:2≠0)] at hu
    exact emb_zero hα hu.symm
  have hb:ι ℚ_[p] α * ι ℚ_[p] m=ι ℚ_[p] β:=by unfold m; rw [←map_mul,mul_div_cancel₀ _ hα]
  let f:ReciprocalSums.Selmer.Geom m≃+Geom α β:=Disk.turn hn hu hb
  obtain ⟨k,hk⟩:=chart_cost ho h₀ h₁
  refine ⟨k+1,?_⟩
  intro b Q hQ hP i hi B _ _ h w hw hs e D hd
  let U:=gate (p:=p) b Q
  let V:=cut U u
  have iv:V≤U:=inf_le_left
  have gentle (g:Γ ℚ_[p]) (hg:g∈U):Gentle g:=fun _ hz=>hi.inertia hg hz
  let P:Geom α β:=(2:ℕ)^e • D
  have fixed (g:Γ ℚ_[p]) (hg:g∈U):act (stable α β) g P=P:=hd g (hs g hg)
  have transported (g:Γ ℚ_[p]) (hg:g∈V):ReciprocalSums.Selmer.act m g (f.symm P)=f.symm P:=by
    apply f.injective
    have tr := turn_action hn hu hb g (show g u=u from hg.2) (f.symm P)
    change act (stable α β) g (f (f.symm P))=f (ReciprocalSums.Selmer.act m g (f.symm P)) at tr
    rw [←tr,f.apply_symm_apply,fixed g (iv hg)]
  obtain ⟨L,hL,hfix⟩:=hk (U:=U) gentle (gate_flip hi) w hw hs e (f.symm P)
    (fun g hg=>project_fixed hn hu hb P g (hd g hg)) V iv transported
  have hdiv:(2:ℕ)^e • f L=(2:ℕ)^k • P:=by
    rw [←map_nsmul,hL,map_nsmul,f.apply_symm_apply]
  have hr (g:Γ ℚ_[p]) (hg:g∈U):act (stable α β) g ((2:ℕ)^k • P)=(2:ℕ)^k • P:=by
    change actHom (stable α β) g _=_
    rw [map_nsmul,show actHom (stable α β) g P=P from fixed g hg]
  have ht (g:Γ ℚ_[p]) (hg:g∈U) (gu:g u=u):act (stable α β) g (f L)=f L:=by
    exact (turn_action hn hu hb g gu L).trans (congrArg f (hfix g ⟨hg,gu⟩))
  obtain ⟨R,hR,he⟩:=descend_division _ e U hr (f L) hdiv ht hu
  have he' : (2:ℕ)^e • R = (2:ℕ)^(k+1) • P:=by rw [pow_succ',mul_smul,hR]
  refine ⟨(2:ℕ)^(k+1) • D-R,extract D R e _ he',fun g hg=>?_⟩
  exact residual (actHom (stable α β) g) D R (k+1) (he g hg)

end ReciprocalSums.CrossPrime.Triad.Odd
end
