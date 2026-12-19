import ReciprocalSums.LevelStructures.CrossKBRecognize

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.WeilPairing.Descent (Split)
open Finset Filter
open scoped Classical Topology

section
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {J n e h b d:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t:G→*Multiplicative (Index h)} {I:Type}

theorem Core.restore (b:ℕ) {u:G→ℕ} {D:Row (m:k)} (hd:D∈Core m u h n e) :
    ∃Y∈Core m u h (n+b) e,move (m:k) b Y=D:=by
  obtain ⟨w,hw,rfl⟩:=hd
  exact ⟨_,⟨w,hw,rfl⟩,paint_shift u n b w⟩

theorem Core.payment (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1)≤h) {C:Row (m:k)} (hc:Ready ⊤ (clock t) (n+1) e C)
    {R:Geom (m:k)} (hR:∀g,(4:ℕ) • (C g n)=act (m:k) g R-R) :
    ∃Y∈Core m (clock t) h (n+1) e,Ready ⊤ (clock t) n e ((64:ℕ) • C-Y):=by
  have he:∀σ,act (m:k) σ ((2:ℕ)^e • R)=(2:ℕ)^e • R:=by
    intro σ
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub,
      show actHom (m:k) σ R-R=(4:ℕ) • C σ n from (hR σ).symm,
      smul_comm,(hc.support σ trivial).kill,smul_zero]
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp he
  obtain ⟨Y,hY,hY'⟩:=Core.lift_head s hg ht hi hZ n hQ.symm
  have H:=minus_ready (scaled_ready hc 64) (Core.ready hh ht hY)
  refine ⟨Y,hY,narrow _ H ?_⟩
  funext σ i
  by_cases h:i=0
  · subst i
    change (64:ℕ) • C σ (0+n)-Y σ (0+n)=0
    rw [zero_add,hY',←hR,←mul_smul,show (16:ℕ)*4=64 by norm_num,sub_self]
  exact (H.support σ trivial).tail (i+n) (by omega)

theorem Core.mark (hm:(m:k)≠0) (hl:(m:k)≠1) (h4:Stiff (m:k))
    (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+b≤h) (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) b e (X i)) :
    ∃φ:I→Fin (2^(e*b)),∀i j,φ i=φ j→
      (2:ℕ)^(6*b) • (X i-X j)∈Core m (clock t) h b e:=by
  induction b generalizing X with
  | zero=>
    refine ⟨fun _=>⟨0,by positivity⟩,fun i j _=>?_⟩
    have he (i:I):X i=0:=funext fun g=>funext fun j=>((hc i).support g trivial).tail j (Nat.zero_le _)
    rw [he i,he j,sub_self,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ b ih=>
    obtain ⟨φ,hφ⟩:=node_mark_top hm hl h4 X hc
    let rep:Set.range φ→I:=fun x=>Classical.choose x.property
    let p:I→I:=fun i=>rep ⟨φ i,i,rfl⟩
    have hp (i:I):φ (p i)=φ i:=Classical.choose_spec (show ∃j,φ j=φ i from ⟨i,rfl⟩)
    have hpi (i j:I) (he:φ i=φ j):p i=p j:=congrArg rep (Subtype.ext he)
    have ht' (i:I):∃Y∈Core m (clock t) h (b+1) e,
        Ready ⊤ (clock t) b e ((64:ℕ) • (X i-X (p i))-Y):=by
      obtain ⟨R,hR⟩:=hφ i (p i) (hp i).symm
      exact Core.payment s hg ht hi hZ hh (minus_ready (hc i) (hc _)) hR
    choose Y hY hX using ht'
    obtain ⟨ψ,hψ⟩:=ih (by omega) _ hX
    let E:Fin (2^(e*b))×Fin (2^e)≃Fin (2^(e*(b+1))):=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        Nat.mul_succ,pow_add])
    refine ⟨fun i=>E (ψ i,φ i),fun i j hij=>?_⟩
    have hp':=E.injective hij
    change (ψ i,φ i)=(ψ j,φ j) at hp'
    have ha:=hψ i j (congrArg Prod.fst hp')
    rw [hpi i j (congrArg Prod.snd hp'),sub_sub_sub_comm,←smul_sub,sub_sub_sub_cancel_right,smul_sub] at ha
    have hb:=Core.rise m (clock t) hh ha
    rw [Nat.mul_succ,pow_add,mul_smul,show (2:ℕ)^6=64 by norm_num]
    have he:=(Core m (clock t) h (b+1) e).add_mem hb
      ((Core m (clock t) h (b+1) e).nsmul_mem
        ((Core m (clock t) h (b+1) e).sub_mem (hY i) (hY j)) ((2:ℕ)^(6*b)))
    rw [sub_add_cancel] at he
    exact he

/-- A finite quotient bound before passing to any limit or taking
rational coefficients. Input positions above b are assumed ordinary
with a common cost d; the remaining b positions cost 6 b more. -/
theorem Core.rate (hm:(m:k)≠0) (hl:(m:k)≠1) (h4:Stiff (m:k))
    (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+b)≤h) (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) (n+b) e (X i))
    (hd:∀i,(2:ℕ)^d • move (m:k) b (X i)∈Core m (clock t) h n e) :
    ∃φ:I→Fin (2^(e*b)),∀i j,φ i=φ j→
      (2:ℕ)^(d+6*b) • (X i-X j)∈Core m (clock t) h (n+b) e:=by
  choose Y hY he using fun i=>Core.restore b (hd i)
  have hV (i:I):Ready ⊤ (clock t) b e ((2:ℕ)^d • X i-Y i):=by
    have hr:=minus_ready (scaled_ready (hc i) (2^d)) (Core.ready hh ht (hY i))
    rw [add_comm n b] at hr
    apply narrow _ hr
    rw [map_sub,map_nsmul,he,sub_self]
  obtain ⟨φ,hφ⟩:=Core.mark hm hl h4 s hg ht hi hZ (by omega) _ hV
  refine ⟨φ,fun i j hij=>?_⟩
  have ha:=hφ i j hij
  rw [sub_sub_sub_comm,←smul_sub,smul_sub] at ha
  have hb:=Core.mono m (clock t) (show b≤n+b by omega) hh ha
  rw [add_comm d _,pow_add,mul_smul]
  have hq:=(Core m (clock t) h (n+b) e).add_mem hb
    ((Core m (clock t) h (n+b) e).nsmul_mem
      ((Core m (clock t) h (n+b) e).sub_mem (hY i) (hY j)) ((2:ℕ)^(6*b)))
  rw [sub_add_cancel] at hq
  exact hq


end
section
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {J n b e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {C D:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)
theorem Core.reduce_rows (s:Depth (m:Cp) J) (hg:cyclo 2 g) (hu:IsLocallyConstant u)
    (hi:∀σ∈inertia,u σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+b)≤h)
    (hd:D∈Core m (clock u) h (n+b) e) (hy:move (m:k) n D=0) :
    (16:ℕ)^b • D∈Core m (clock u) h n e:=by
  induction b generalizing D with
  | zero=>rw [pow_zero,one_smul];exact hd
  | succ b ih=>
    have hz:∀σ,D σ (n+b)=0:=by
      intro σ
      rw [add_comm]
      exact congrFun (congrFun hy σ) b
    have hd':=Core.drop s hg hu hi hZ (n:=n+b) hh hd hz
    rw [pow_succ,mul_smul]
    exact ih (by omega) hd' (by rw [map_nsmul,hy,smul_zero])

/-- Simultaneous pressure on the original opposite clocks. Clearance
of b positions of the test row costs at most 16^b and rotates the tested
row by exactly b positions. -/
theorem Core.retreat_to (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,u σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+b)≤h)
    (hc:Ready ⊤ (clock t) (n+b) e C) (hd:D∈Core m (clock u) h (n+b) e)
    (hx:Against hm hl (clock u) (n+b) e D C)
    {Y:Row (m:k)} (hw:Y∈Walls (m:k) (clock u) (n+b) e)
    (hz:move (m:k) n (D-Y)=0) :
    (16:ℕ)^b • (D-Y)∈Core m (clock u) h n e ∧
      Against hm hl (clock u) n e ((16:ℕ)^b • (D-Y)) (move (m:k) b C):=by
  have hy:=Core.wall m (clock u) hh hw
  have hV:=Core.reduce_rows s hg hu hi hZ hh ((Core _ _ _ _ _).sub_mem hd hy) hz
  have hX:=clear_test hm hl (clocks ht ho hh) hc (Core.ready hh hu hd)
    (Core.ready hh hu hy) hx hw (16^b)
  exact ⟨hV,rotate_width hm hl (Core.ready (by omega) hu hV) hX⟩

end
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
variable {m:ℚ} {J n b e h j:ℕ} {g:G} {Z:Points (m:Cp)→+Cp}
variable {t u:G→*Multiplicative (Index h)} {D Y:Row (m:k)}
variable (hm:(m:k)≠0) (hl:(m:k)≠1)

/-- Only the b entries to the right of the last paid Kummer
coefficient can contribute to the size of the singular quotient. -/
theorem Core.compare (s:Depth (m:Cp) J) (hg:cyclo 2 g) (ht:IsLocallyConstant t)
    (hu:IsLocallyConstant u) (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:NormalLog (m:=m) Z) (hh:e+(n+1+b)≤h)
    (hd:D∈Core m (clock u) h (n+1+b) e)
    (hw:Y∈Walls (m:k) (clock u) (n+1+b) e) (hz:move (m:k) (n+1) (D-Y)=0)
    (h4:Stiff (m:k)) {L:Points (m:k)→+k} (hL:Matches L)
    {U:Points (m:k)} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom (m:k)} (he:((2:ℕ)^e) • P=base (m:k) U)
    (hP:∀σ,((16:ℕ)^b • (D-Y)) σ n=act (m:k) σ P-P)
    {I:Type} (X:I→Row (m:k)) (hc:∀i,Ready ⊤ (clock t) (n+1+b) e (X i))
    (hx:∀i,Against hm hl (clock u) (n+1+b) e D (X i)) :
    ∃φ:I→Fin (2^(e*b)),∀i l,φ i=φ l→
      (2:ℕ)^((j+7)*(n+1)+6*b) • (X i-X l)∈Core m (clock t) h (n+1+b) e:=by
  have hi' (σ:G) (hσ:σ∈inertia) : u σ=1:=by
    have h' := ho σ
    rw [hi σ hσ] at h'
    change 0+(u σ).toAdd=0 at h'
    rw [zero_add] at h'
    exact congrArg Multiplicative.ofAdd h'
  apply Core.rate hm hl h4 s hg ht hi hZ hh X hc
  intro i
  obtain ⟨hV,hX⟩:=Core.retreat_to hm hl s hg ht hu ho hi' hZ hh (hc i) hd (hx i) hw hz
  have hC:=move_rotate (n:=n+1) (b:=b) (hc i)
  exact Core.recognize hm hl s hg ht hi hZ (by omega) hu ho hC hV hX
    h4 hL hj he hP (n+1) le_rfl (fun σ=>(hC.support σ trivial).tail)


end ReciprocalSums.CrossDyad.Node
end
