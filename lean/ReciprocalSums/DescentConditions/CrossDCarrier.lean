import ReciprocalSums.DescentConditions.CrossDAugment
import ReciprocalSums.DescentConditions.CrossDLog
import ReciprocalSums.DescentCohomology.CTCarrier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "R" => PadicInt.toZModPow (p:=2)
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {J h n e b j:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {v:ℕ→L} {c:Index h→O}
variable {d w:Index h→Geom (m:k)}

variable {l:Points (m:k)→+k}

theorem priced_drop (s:Depth (m:C) J) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+(n+1)≤h)
    (hd:d∈node_paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:R (e+1) (∑i,c i)=0) :
    ∃w:Index h→Geom (m:k),w∈node_paid m (clock t) h e ∧
      Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • w) (fun i=>((antiDiff c i:O):k)) ∧
      paint (m:k) (clock t) h (n+1) d-paint (m:k) (clock t) h n w ∈
        Walls (m:k) (clock t) (n+1) e:=by
  have h0:(fun i=>((antiDiff c i:O):k))=antiDiff (fun i=>(c i:k)):=by
    funext i
    simp only [antiDiff,PadicInt.coe_sum,PadicInt.coe_neg]
  have hp (i:Index h):thin m (((2:ℕ)^e • d) i):=hd.2 s i
  have hl:∀i,‖((antiDiff c i:O):k)‖≤1/2:=by
    have hb:=prefix_bound _ (he.small (hv.2 h).1 hZ hp)
    rw [←h0] at hb
    exact hb
  obtain ⟨W,⟨hW,hw,hc'⟩,_⟩:=node_encode s hg h
    (hv.2 h).1 ht hi (clock_zero t g) hZ (fun i=>((antiDiff c i:O):k)) hl
  obtain ⟨w,hw',he'⟩:=node_supported s hW hw e
  refine ⟨w,hw',by rw [he']; exact hc',?_⟩
  rw [←paint_diff hh hw'.1,←map_sub]
  apply priced_wall hh
  rw [smul_sub,diff_smul,he']
  have heq:Encodes (m:=m) g (v h) h t Z (diff W) (diff (fun i=>((antiDiff c i:O):k))):=by
    intro i
    change _=Z (local_view m (W (i-1)-W i))
    rw [weave_diff,map_sub,hc',hc',map_sub,map_sub]
  have hshift:Shift t ((2:ℕ)^e • d-diff W):=by
    intro σ i
    change actHom (m:k) σ (((2:ℕ)^e • d) i-(W (i-1)-W i))=
      ((2:ℕ)^e • d) (i+(t σ).toAdd)-(W (i+(t σ).toAdd-1)-W (i+(t σ).toAdd))
    have hh':= (scaled t d _).mpr hd.1
    rw [map_sub,map_sub]
    change act (m:k) σ _-(act (m:k) σ _-act (m:k) σ _)=_
    rw [hh',hW,hW,show i-1+(t σ).toAdd=i+(t σ).toAdd-1 by abel]
  have hthin (i:Index h):thin m (((2:ℕ)^e • d-diff W) i):=by
    change Tube.ball (1/2) (local_view m (((2:ℕ)^e • d) i-(W (i-1)-W i)))
    rw [map_sub,map_sub]
    exact node_diff_small s (hp i) (node_diff_small s (hw _) (hw _))
  apply node_divided_of_small s hZ hshift hthin
  apply ((he.sub heq).precision (hv.2 h).1 (by positivity)).mpr
  intro i
  have hi':R (e+1) (c i-(antiDiff c (i-1)-antiDiff c i))=0:=by
    rw [map_sub,map_sub,sub_eq_zero]
    exact (congrFun (prefix_turn c (e+1) hc) i).symm
  have hz:=(small_iff _ _).mp hi'
  rw [pow_succ,PadicInt.coe_sub,PadicInt.coe_sub] at hz
  exact hz

theorem priced_prefix (s:Depth (m:C) J) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:d∈node_paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:Digits e b j c) :
    ∃w:Index h→Geom (m:k),w∈node_paid m (clock t) h e ∧
      (1/2:ℝ)^j≤‖Z (local_view m ((2:ℕ)^e • (∑i,w i)))‖ ∧
      paint (m:k) (clock t) h (n+1+b) d-paint (m:k) (clock t) h (n+1) w ∈
        Walls (m:k) (clock t) (n+1+b) e:=by
  induction b generalizing c d with
  | zero =>
    refine ⟨d,hd,?_,by rw [sub_self];exact AddSubgroup.zero_mem _⟩
    have heq:toC (algebraMap k L (∑i,(c i:k)))=Z (local_view m ((2:ℕ)^e • (∑i,d i))):=by
      rw [←weave_total hv h (t g).toAdd (fun i=>(c i:k)),map_sum,Finset.smul_sum,map_sum,map_sum]
      exact Finset.sum_congr rfl (fun i _=>he i)
    rw [←heq,input_norm]
    exact hc.low
  | succ b ih =>
    obtain ⟨u,hu,hU,h₁⟩:=priced_drop (n:=n+1+b) s hg hv ht hi hZ (by omega) hd he hc.total
    obtain ⟨w,hw,hz,h₂⟩:=ih (by omega) hu hU (hc.next (by omega) hj)
    refine ⟨w,hw,hz,?_⟩
    have h₃:=(Walls_mono (m:k) (clock t) (Nat.le_succ (n+1+b)) e) h₂
    have h₄:=(Walls (m:k) (clock t) (n+1+b+1) e).add_mem h₁ h₃
    rw [sub_add_sub_cancel] at h₄
    exact h₄

private theorem norm_chart {a:k} {b:C} (h:algebraMap k C a=b)
    (L₀:Points a→+k) (hl:Matches L₀) (Z₀:Points b→+C)
    (hz:∀P,Tube.ball 1 P → Filter.Tendsto (Tube.sectionAt P) Filter.atTop (nhds (Z₀ P)))
    (P:Points a) :
    ‖Z₀ (pointHom (algebraMap k C) h P)‖=‖L₀ P‖ := by
  subst b
  change ‖Z₀ (liftC a P)‖=‖L₀ P‖
  rw [←hl Z₀ hz, jnorm]

private theorem eq_some {a x y x' y':C} {h:(E a).Nonsingular x y}
    {h':(E a).Nonsingular x' y'} (he:x=x' ∧ y=y') :
    (.some x y h : Points a)=.some x' y' h' := by
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  exact he

theorem measured_base (hZ:NormalLog (m:=m) Z)
    (hl:Matches l) (P:Points (m:k)) :
    ‖Z (local_view m (base (m:k) P))‖=‖l P‖:=by
  have h:algebraMap k C (m:k)=(m:C):=map_ratCast _ _
  have hp : local_view m (base (m:k) P)=pointHom (algebraMap k C) h P := by
    cases P with
    | zero => rfl
    | some x y a =>
      refine eq_some ?_
      change evaluate2 (ι k x)=algebraMap k C x ∧ evaluate2 (ι k y)=algebraMap k C y
      simp only [ReciprocalSums.Selmer.ι,←IsScalarTower.algebraMap_apply k (PadicAlgCl 2) C,and_self]
  rw [hp]
  exact norm_chart h l hl Z (fun x hx=>(hZ x hx).1) P

theorem priced_point (s:Depth (m:C) J) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hl:Matches l) (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:d∈node_paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:Digits e b j c) :
    Valued m l (clock t) n b e j (paint (m:k) (clock t) h (n+1+b) d):=by
  obtain ⟨w,hw,hz,hwall⟩:=priced_prefix s hg hv ht hi hZ hh hj hd he hc
  refine ⟨_,hwall,?_⟩
  rw [sub_sub_cancel]
  have hm:paint (m:k) (clock t) h (n+1) w ∈ Core m (clock t) h (n+1) e:=⟨w,hw,rfl⟩
  constructor
  · funext σ i
    exact Core.tail hm σ (i+(n+1)) (by omega)
  let Q:=∑i,w i
  have hs (σ:G):act (m:k) σ ((2:ℕ)^e • Q)=(2:ℕ)^e • Q:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub]
    change (2:ℕ)^e • (act (m:k) σ (∑i,w i)-∑i,w i)=0
    rw [←paint_top (clock t) n,←Pi.smul_apply,←Pi.smul_apply,Core.kill hm]
    rfl
  obtain ⟨P,hP⟩:=(act_fixed _).mp hs
  refine ⟨Q,P,hP.symm,?_,paint_top (clock t) n w⟩
  rw [←measured_base hZ hl P,hP]
  exact hz


end ReciprocalSums.CrossDyad.Node
end
