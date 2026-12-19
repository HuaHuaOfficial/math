import ReciprocalSums.Descent.SplitPrimes.Convolution

/-! The ordinary Kummer line before imposing any strict condition.
An arbitrary local representative may be used; no global divisibility,
nor even algebraicity over Q of that local point, is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Clocks ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
local notation "ℓ" => ℚ_[2]
local notation "cast₂" => Rat.castHom ℓ

variable {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ} {hm:m≠0} {hl:m≠1}
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}

theorem branch_move (A:Γ ℚ) (σ:Γ ℓ) (t:Γ ℚ)
    (ht:t=A⁻¹*resGal cast₂ σ*A) (Y:Geom m) :
    branchAt m A (actHom m t Y)=actHom (m:ℓ) σ (branchAt m A Y) := by
  have hi (x:AA):branch A (t x)=σ (branch A x):=by
    rw [ht]
    change closureMap cast₂ ((A*(A⁻¹*resGal cast₂ σ*A)) x)=σ (branch A x)
    rw [←mul_assoc,mul_inv_cancel_left]
    exact over_act cast₂ σ (A x)
  rw [←actual,←actual]
  exact follows (branch A) (coordinates A m) t σ.toRingHom (σ.commutes (m:ℓ)) hi Y

theorem lift_local_torsion (hm:m≠0) (hl:m≠1) (a:ℕ) (A:Γ ℚ)
    (V:B→Geom (m:ℓ)) (hV:∀s,(2:ℕ)^a • V s=0) :
    ∃W:packet m B a,∀s,branchAt m A (W.val s)=V s := by
  choose W hW using fun s=>division (branch A) (coordinates A m)
    hm hl 0 a (V s) ((hV s).trans (map_zero _).symm)
  have hi:Function.Injective (pointHom (branch A) (coordinates A m)):=
    onPoints_injective (branch A) (coordinates A m)
  refine ⟨⟨W,?_⟩,fun s=>(actual A m _).symm.trans (hW s)⟩
  intro s
  apply hi
  rw [map_nsmul,hW,hV,map_zero]

def LocalDiff (a:ℕ) (X V:B→Geom (m:ℓ)) (d:Γ ℓ→B) : Prop :=
  ∃U:B→Geom (m:ℓ),(∀s,(2:ℕ)^a • U s=X s-V s) ∧
    ∀σ:Γ ℓ,∀s,act (m:ℓ) σ (U (s-d σ))=U s

theorem adjusted (hm:m≠0) (hl:m≠1) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (κ:B→ℤ) (x W z:packet m B a) (σ:Γ ℚ) (v:B)
    (he:∀s,charge κ x.val s=z.val s+
      (actHom m σ (W.val (s-v))-W.val s)) :
    price q κ (beat hm hl q b n x)=beat hm hl q b n z+
      (weight (q v) (σact σ (beat hm hl q b n W))-beat hm hl q b n W) := by
  have hx:scan hm hl q hb hn (composed κ x) =
      scan hm hl q hb hn (z-W)+weight (q v) (σact σ (scan hm hl q hb hn W)) := by
    apply beat_law hm hl q hb hn
    intro s
    rw [composed_value,he]
    change z.val s+(_-W.val s)=z.val s-W.val s+_
    abel
  rw [scan_charge,map_sub] at hx
  change price q κ (scan hm hl q hb hn x)=scan hm hl q hb hn z+
    (weight (q v) (σact σ (scan hm hl q hb hn W))-scan hm hl q hb hn W)
  rw [hx]
  abel

theorem charge_move (R:B→Geom m) (κ:B→ℤ) (u:cutGroup χ→*Multiplicative B)
    (g:cutGroup χ) (s:B) :
    charge κ (fun i=>actHom m g.val (R (i-(u g).toAdd))-R i) s=
      actHom m g.val (charge κ R (s-(u g).toAdd))-charge κ R s :=
  charged_cob R κ u g s

theorem ordinary_cost (E:Integral.Entry hm hl u c X Y)
    (q:B→+Grid h) (κ:B→ℤ) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A)
    (V R:B→Geom (m:ℓ)) (hR:∀s,(2:ℕ)^a • R s=V s)
    (hp:LocalDiff a (charge κ (fun s=>branchAt m A (Integral.pile c X s))) V
      (fun σ=>(u (t σ)).toAdd)) :
    ∃(W:packet m B a) (z:Γ ℓ→packet m B a),
      (∀σ s,branchAt m A ((z σ).val s)=
        actHom (m:ℓ) σ (R (s-(u (t σ)).toAdd))-R s) ∧
      ∀σ,price q κ (extract E q a b n (t σ))=beat hm hl q b n (z σ)+
        (weight (q (u (t σ)).toAdd) (σact (t σ).val (beat hm hl q b n W))-beat hm hl q b n W) := by
  obtain ⟨U,hU,hu⟩:=hp
  let H:B→Geom m:=fun s=>Integral.halves (geometric_half hm hl) (Integral.pile c X s) a
  have hH (s:B):(2:ℕ)^a • H s=Integral.pile c X s:=Integral.many _ _ _
  let C:=charge κ H
  let V':=fun s=>branchAt m A (C s)-U s-R s
  have hV':∀s,(2:ℕ)^a • V' s=0:=by
    intro s
    unfold V' C
    rw [smul_sub,smul_sub,hR,hU,←map_nsmul,charge_smul,
      show (fun t=>(2:ℕ)^a • H t)=Integral.pile c X from funext hH,charge_map]
    abel
  obtain ⟨W,hW⟩:=lift_local_torsion hm hl a A V' hV'
  let x:=fun σ:Γ ℓ=>(⟨row hm hl u c X a (t σ),E.1 a (t σ)⟩:packet m B a)
  let T:=fun (σ:Γ ℓ) (s:B)=>actHom m (t σ).val (W.val (s-(u (t σ)).toAdd))-W.val s
  have hT (σ:Γ ℓ) (s:B):(2:ℕ)^a • T σ s=0:=by
    unfold T
    rw [smul_sub,←map_nsmul,W.property _,W.property _,map_zero,sub_zero]
  let z:=fun σ:Γ ℓ=>composed κ (x σ)-(⟨T σ,hT σ⟩:packet m B a)
  have hz (σ:Γ ℓ) (s:B):(z σ).val s=
      charge κ (x σ).val s-T σ s:=by
    change (composed κ (x σ)).val s-T σ s=_
    rw [composed_value]
  refine ⟨W,z,?_,?_⟩
  · intro σ s
    rw [hz]
    change branchAt m A (charge κ (fun i=>actHom m (t σ).val (H (i-(u (t σ)).toAdd))-H i) s-
      (actHom m (t σ).val (W.val (s-(u (t σ)).toAdd))-W.val s))=_
    rw [charge_move H κ u (t σ) s,map_sub,map_sub,map_sub,branch_move A σ _ (ht σ),branch_move A σ _ (ht σ),
      hW,hW]
    unfold V' C
    simp only [map_sub]
    have he:actHom (m:ℓ) σ (U (s-(u (t σ)).toAdd))=U s:=hu σ s
    rw [he]
    abel
  intro σ
  apply adjusted hm hl q hb hn κ (x σ) W (z σ) (t σ).val (u (t σ)).toAdd
  intro s
  rw [hz]
  exact (sub_add_cancel _ (T σ s)).symm

theorem original_moves (E:Integral.Entry hm hl u c X Y) (s:B) (g:cutGroup χ) :
    actHom m g.val (Integral.pile c X (s-(u g).toAdd))=Integral.pile c X s := by
  have he:=E.1 0 g s
  rw [pow_zero,one_smul] at he
  exact sub_eq_zero.mp he

theorem lives (E:Integral.Entry hm hl u c X Y)
    (κ:B→ℤ) (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A)
    (V:B→Geom (m:ℓ))
    (hp:LocalDiff a (charge κ (fun s=>branchAt m A (Integral.pile c X s))) V
      (fun σ=>(u (t σ)).toAdd)) :
    ∀σ:Γ ℓ,∀s,actHom (m:ℓ) σ (V (s-(u (t σ)).toAdd))=V s := by
  obtain ⟨U,hU,hu⟩:=hp
  intro σ s
  have h₁ (j:B) : V j=branchAt m A (charge κ (Integral.pile c X) j)-(2:ℕ)^a • U j := by
    rw [hU,charge_map,sub_sub_cancel]
  rw [h₁,h₁ s,map_sub,map_nsmul,show actHom (m:ℓ) σ (U (s-(u (t σ)).toAdd))=U s from hu σ s,
    ←branch_move A σ _ (ht σ)]
  congr 2
  rw [charge_map,charge,charge]
  refine Finset.sum_congr rfl fun v _=>?_
  rw [sub_right_comm s _ v,original_moves E]

omit [AddCommGroup B] [Fintype B] in
theorem any_roots (hm:m≠0) (hl:m≠1) (V:B→Geom (m:ℓ)) (a:ℕ) :
    ∃R:B→Geom (m:ℓ),∀s,(2:ℕ)^a • R s=V s := by
  have h₀:(m:ℓ)≠0:=by exact_mod_cast hm
  have h₁:(m:ℓ)≠1:=by exact_mod_cast hl
  exact ⟨fun s=>Integral.halves (geometric_half h₀ h₁) (V s) a,
    fun s=>Integral.many _ _ _⟩

theorem native (E:Integral.Entry hm hl u c X Y)
    (q:B→+Grid h) (κ:B→ℤ) (hb:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (A:Γ ℚ) (t:Γ ℓ→cutGroup χ)
    (ht:∀σ,(t σ).val=A⁻¹*resGal cast₂ σ*A) :
    let V:=charge κ (fun s=>branchAt m A (Integral.pile c X s))
    (∀σ:Γ ℓ,∀s,actHom (m:ℓ) σ (V (s-(u (t σ)).toAdd))=V s) ∧
    ∃(R:B→Geom (m:ℓ)) (z:Γ ℓ→packet m B a),
      (∀s,(2:ℕ)^a • R s=V s) ∧
      (∀σ s,branchAt m A ((z σ).val s)=
        actHom (m:ℓ) σ (R (s-(u (t σ)).toAdd))-R s) ∧
      ∀σ,price q κ (extract E q a b n (t σ))=beat hm hl q b n (z σ) := by
  intro V
  let H:B→Geom m:=fun s=>Integral.halves (geometric_half hm hl) (Integral.pile c X s) a
  have hH (s:B):(2:ℕ)^a • H s=Integral.pile c X s:=Integral.many _ _ _
  let R:=fun s=>branchAt m A (charge κ H s)
  have hp:LocalDiff 0 V V (fun σ=>(u (t σ)).toAdd):=by
    refine ⟨fun _=>0,fun _=>?_,fun σ _=>?_⟩
    · rw [smul_zero,sub_self]
    exact act_zero _
  let z:=fun σ:Γ ℓ=>composed κ (⟨row hm hl u c X a (t σ),E.1 a (t σ)⟩:packet m B a)
  refine ⟨lives E κ A t ht V hp,R,z,?_,?_,?_⟩
  · intro s
    unfold R V
    rw [←map_nsmul,charge_smul,show (fun t=>(2:ℕ)^a • H t)=Integral.pile c X from funext hH,
      charge_map]
  · intro σ s
    unfold z R
    rw [composed_value]
    change branchAt m A (charge κ (fun i=>actHom m (t σ).val (H (i-(u (t σ)).toAdd))-H i) s)=_
    rw [charge_move H κ u (t σ) s,map_sub,branch_move A σ _ (ht σ)]
  intro σ
  exact (scan_charge hm hl q hb hn κ (⟨row hm hl u c X a (t σ),E.1 a (t σ)⟩:packet m B a)).symm


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
