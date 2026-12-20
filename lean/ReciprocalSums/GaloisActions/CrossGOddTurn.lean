import ReciprocalSums.DescentConditions.CrossDFrame
import ReciprocalSums.GaloisActions.CrossGOddGrid

/-! Odd places: the square-root twist is retained. Its cost is one factor
of two after division. On the uncut subgroup only the x-coordinate descends. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.CrossPrime.Triad.Odd
open ReciprocalSums.Selmer (Ω Γ ι emb_zero)
open G5.CTSk (act actHom act_mul act_add)
open ReciprocalSums.WeilPairing.FixedOdd.Node (rawX)
open WeierstrassCurve
open scoped Classical
section
variable {p:ℕ} [Fact p.Prime] {α β m:ℚ_[p]}
    {u:Ω ℚ_[p]} (hu:u≠0) (ha:u^2=ι ℚ_[p] α) (hb:ι ℚ_[p] α*ι ℚ_[p] m=ι ℚ_[p] β)

private theorem same_some {F:Type} [Field F] {a b x y x' y':F}
    {h:(E a b).Nonsingular x y} {h':(E a b).Nonsingular x' y'}
    (he:x=x' ∧ y=y') :
    (.some x y h : Points a b)=.some x' y' h' := by
  rw [Affine.Point.some.injEq]
  exact he


private theorem some_same {F:Type} [Field F] {a b x y x' y':F}
    {h:(E a b).Nonsingular x y} {h':(E a b).Nonsingular x' y'}
    (he:(.some x y h : Points a b)=.some x' y' h') : x=x' :=
  by rw [Affine.Point.some.injEq] at he; exact he.1

theorem turn_action (g:Γ ℚ_[p]) (hg:g u=u) (P:ReciprocalSums.Selmer.Geom m) :
    act (stable α β) g (Disk.turn hu ha hb P) =
      Disk.turn hu ha hb (ReciprocalSums.Selmer.act m g P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    refine same_some ?_
    change g (u^2*x)=u^2*g x ∧ g (u^3*y)=u^3*g y
    simp [hg]

theorem turn_raw (g:Γ ℚ_[p]) (P:ReciprocalSums.Selmer.Geom m)
    (hf:act (stable α β) g (Disk.turn hu ha hb P)=Disk.turn hu ha hb P) :
    g (rawX P)=rawX P := by
  cases P with
  | zero => exact map_zero g
  | some x y h =>
    have he : g (u^2*x)=u^2*x := some_same hf
    rw [map_mul,ha,show g (ι ℚ_[p] α)=ι ℚ_[p] α from g.commutes _] at he
    have hn : ι ℚ_[p] α≠0 := by rw [←ha]; exact pow_ne_zero 2 hu
    exact mul_left_cancel₀ hn he

theorem project_fixed (P:Geom α β) (g:Γ ℚ_[p]) (hg:act (stable α β) g P=P) (k:ℕ) :
    g (rawX (k • (Disk.turn hu ha hb).symm P))=rawX (k • (Disk.turn hu ha hb).symm P) := by
  apply turn_raw hu ha hb
  rw [map_nsmul,AddEquiv.apply_symm_apply]
  change actHom (stable α β) g (k • P)=_
  rw [map_nsmul,show actHom (stable α β) g P=P from hg]

theorem descend_division (P:Geom α β) (e:ℕ) (U:Subgroup (Γ ℚ_[p]))
    (hp:∀g∈U,act (stable α β) g P=P) (Q:Geom α β) (hq:(2:ℕ)^e • Q=P)
    (hfix:∀g∈U,g u=u→act (stable α β) g Q=Q) (ha:u^2=ι ℚ_[p] α) :
    ∃R:Geom α β,(2:ℕ)^e • R=(2:ℕ) • P ∧ ∀g∈U,act (stable α β) g R=R := by
  by_cases he:∀g∈U,g u=u
  · refine ⟨Q+Q,by rw [nsmul_add,hq,two_nsmul],fun g hg=>?_⟩
    rw [act_add,hfix g hg (he g hg)]
  push Not at he
  obtain ⟨t,ht,ht'⟩:=he
  have flip (g:Γ ℚ_[p]):g u=u ∨ g u= -u:=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,ha,show g (ι ℚ_[p] α)=ι ℚ_[p] α from g.commutes _])
  have hneg:t u= -u:=(flip t).resolve_left ht'
  have heq (z:Γ ℚ_[p]) (hz:z∈U) (hv:z u= -u):act (stable α β) z Q=act (stable α β) t Q:=by
    have hstay:(t⁻¹*z) u=u:=by
      rw [AlgEquiv.mul_apply,hv,←hneg]
      exact t.symm_apply_apply _
    have hh:=congrArg (act (stable α β) t) (hfix _ (U.mul_mem (U.inv_mem ht) hz) hstay)
    rwa [←act_mul,mul_inv_cancel_left] at hh
  refine ⟨Q+act (stable α β) t Q,?_,?_⟩
  · change (2:ℕ)^e • (Q+actHom (stable α β) t Q)=_
    rw [nsmul_add,←map_nsmul,hq,show actHom (stable α β) t P=P from hp t ht,two_nsmul]
  intro g hg
  rw [act_add,←act_mul]
  rcases flip g with hh|hh
  · rw [hfix g hg hh,heq (g*t) (U.mul_mem hg ht) (by
      rw [AlgEquiv.mul_apply,hneg,map_neg,hh])]
  rw [heq g hg hh,hfix (g*t) (U.mul_mem hg ht) (by
    rw [AlgEquiv.mul_apply,hneg,map_neg,hh,neg_neg]),add_comm]
end

end ReciprocalSums.CrossPrime.Triad.Odd
end
