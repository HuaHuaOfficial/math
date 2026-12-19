import ReciprocalSums.DescentCohomology.CTDigits
import ReciprocalSums.DescentCohomology.CTQuote

/-!
# The real ordinary row after removing b leading zeros
The same table, arithmetic Frobenius and logarithm are kept.  A formal
antiderivative of the integral normal basis coordinates is first
realised by small algebraic points, and only the error is divided.
All walls are at the original exponent and the original width.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator
open ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "R" => PadicInt.toZModPow (p:=2)
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e b j:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {v:ℕ→L} {c:Index h→O}
variable {d w:Index h→Geom (m:k)}

theorem priced_wall (hh:e+n≤h) (hV:Divided t ((2:ℕ)^e • d) e) :
    paint (m:k) (clock t) h n d ∈ Walls (m:k) (clock t) n e:=by
  obtain ⟨w,hw,hs⟩:=hV
  have hx:(2:ℕ)^e • (d-w)=0:=by
    rw [smul_sub,show (2:ℕ)^e • w=(2:ℕ)^e • d from funext hw,sub_self]
  have hw0:paint (m:k) (clock t) h n w=0:=by
    funext σ
    change read n (charge (m:k) (clock t) h σ w)=0
    have hq:charge (m:k) (clock t) h σ w=0:=by
      funext i
      change act (m:k) σ (w (i-(t σ).toAdd.val))-w i=0
      rw [ZMod.natCast_zmod_val,hs,sub_self]
    rw [hq,map_zero]
  refine ⟨read n (d-w),fun j hj=>read_limit _ hj,?_,?_⟩
  · intro j
    rw [←Pi.smul_apply,←map_nsmul,hx,map_zero]
    rfl
  have hx' (i:Index h):(2:ℕ)^e • (d-w) i=0:=congrFun hx i
  rw [←paint_wall hh hx',map_sub,hw0,sub_zero]

theorem priced_drop (s:Sample K ε m) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+(n+1)≤h)
    (hd:d∈paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:R (e+1) (∑i,c i)=0) :
    ∃w:Index h→Geom (m:k),w∈paid m (clock t) h e ∧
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
  obtain ⟨W,⟨hW,hw,hc'⟩,_⟩:=LocalTwo.Unram.Generator.encode s hg h
    (hv.2 h).1 ht hi (clock_zero t g) hZ (fun i=>((antiDiff c i:O):k)) hl
  obtain ⟨w,hw',he'⟩:=supported s hW hw e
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
    exact diff_small s (hp i) (diff_small s (hw _) (hw _))
  apply divided_of_small s hZ hshift hthin
  apply ((he.sub heq).precision (hv.2 h).1 (by positivity)).mpr
  intro i
  have hi':R (e+1) (c i-(antiDiff c (i-1)-antiDiff c i))=0:=by
    rw [map_sub,map_sub,sub_eq_zero]
    exact (congrFun (prefix_turn c (e+1) hc) i).symm
  have hz:=(small_iff _ _).mp hi'
  rw [pow_succ,PadicInt.coe_sub,PadicInt.coe_sub] at hz
  exact hz

theorem priced_prefix (s:Sample K ε m) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:d∈paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:Digits e b j c) :
    ∃w:Index h→Geom (m:k),w∈paid m (clock t) h e ∧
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

end ReciprocalSums.DescentCohomology.Bank.FiniteRow

namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e b j:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {v:ℕ→L} {c:Index h→O}
variable {d:Index h→Geom (m:k)} {l:Points (m:k)→+k}

theorem base_scale (P:Points (m:k)) (r:ℕ) :
    base (m:k) (r • P)=r • base (m:k) P:=
  map_nsmul (pointHom (m:=(m:k)) (ι k) rfl) r P

theorem measured_base (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    (hl:IsQLog l) (P:Points (m:k)) (hp:thin m (base (m:k) P)) :
    ‖Z (local_view m (base (m:k) P))‖=‖l P‖:=by
  obtain ⟨hm,hu,h4⟩:=data s
  have hspot (Q:Points (m:k)):
      algebraMap k C (qspot Q)=Tube.spot (local_view m (base (m:k) Q)):=by
    cases Q with
    | zero => exact map_zero _
    | some x y a =>
      change algebraMap k C (-(x-1)/(y-(x-1)))=
        -(evaluate2 (ι k x)-1)/(evaluate2 (ι k y)-(evaluate2 (ι k x)-1))
      simp only [map_div₀,map_neg,map_sub,map_one,ReciprocalSums.Selmer.ι,
        ←IsScalarTower.algebraMap_apply k (PadicAlgCl 2) C]
  have hu':thin m (base (m:k) ((4:ℕ) • P)):=by
    rw [base_scale]
    exact thin_mul s hp 2
  have h₁:=(small_isometry hZ hu').1
  rw [←hspot,jnorm,base_scale,map_nsmul,map_nsmul,nsmul_eq_mul,
    Nat.cast_ofNat,norm_mul,show (4:C)=(2:C)^2 by norm_num,norm_pow,CM.Tate.two_norm] at h₁
  rw [(hl.norm hm hu h4 P).1]
  linarith

/-- A same-precision leading Kummer point after removal of all higher walls. -/
def Valued (m:ℚ) (l:Points (m:k)→+k) (t:G→ℕ) (n b e j:ℕ) (y:Row (m:k)) : Prop :=
  ∃Y:Row (m:k),Y∈Walls (m:k) t (n+1+b) e ∧ move (m:k) (n+1) (y-Y)=0 ∧
    ∃(Q:Geom (m:k)) (P:Points (m:k)),(2:ℕ)^e • Q=base (m:k) P ∧
      (1/2:ℝ)^j≤‖l P‖ ∧ ∀σ,(y-Y) σ n=act (m:k) σ Q-Q

theorem priced_point (s:Sample K ε m) (hg:cyclo 2 g) (hv:Compatible g v)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hl:IsQLog l) (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:d∈paid m (clock t) h e)
    (he:Encodes (m:=m) g (v h) h t Z ((2:ℕ)^e • d) (fun i=>(c i:k)))
    (hc:Digits e b j c) :
    Valued m l (clock t) n b e j (paint (m:k) (clock t) h (n+1+b) d):=by
  obtain ⟨w,hw,hz,hwall⟩:=priced_prefix s hg hv ht hi hZ hh hj hd he hc
  refine ⟨_,hwall,?_⟩
  rw [sub_sub_cancel]
  have hm:paint (m:k) (clock t) h (n+1) w ∈ Native m (clock t) h (n+1) e:=⟨w,hw,rfl⟩
  constructor
  · funext σ i
    exact Native.tail hm σ (i+(n+1)) (by omega)
  let Q:=∑i,w i
  have hs (σ:G):act (m:k) σ ((2:ℕ)^e • Q)=(2:ℕ)^e • Q:=by
    change actHom (m:k) σ _=_
    rw [map_nsmul,←sub_eq_zero,←smul_sub]
    change (2:ℕ)^e • (act (m:k) σ (∑i,w i)-∑i,w i)=0
    rw [←paint_top (clock t) n,←Pi.smul_apply,←Pi.smul_apply,Native.kill hm]
    rfl
  obtain ⟨P,hP⟩:=(act_fixed _).mp hs
  have hp:thin m (base (m:k) P):=by
    rw [hP]
    unfold Q
    rw [Finset.smul_sum]
    exact thin_total s (hw.2 s)
  refine ⟨Q,P,hP.symm,?_,paint_top (clock t) n w⟩
  rw [←measured_base s hZ hl P hp,hP]
  exact hz

variable {y z:Row (m:k)} {a:G→ℕ}

theorem Valued.replace (hv:Valued m l a n b e j y)
    (hz:z-y∈Walls (m:k) a (n+1+b) e) : Valued m l a n b e j z:=by
  obtain ⟨Y,hY,h₁,Q,P,h₂,h₃,h₄⟩:=hv
  refine ⟨z-y+Y,(Walls _ _ _ _).add_mem hz hY,?_⟩
  rw [show z-(z-y+Y)=y-Y by abel]
  exact ⟨h₁,Q,P,h₂,h₃,h₄⟩

theorem Valued.scale (hv:Valued m l a n b e j y) (r:ℕ) :
    Valued m l a n b e (j+r) ((2:ℕ)^r • y):=by
  obtain ⟨Y,hY,h₁,Q,P,h₂,h₃,h₄⟩:=hv
  refine ⟨(2:ℕ)^r • Y,(Walls _ _ _ _).nsmul_mem hY _,?_⟩
  rw [←smul_sub,map_nsmul,h₁,smul_zero]
  refine ⟨rfl,(2:ℕ)^r • Q,(2:ℕ)^r • P,?_,?_,?_⟩
  · rw [smul_comm _ _ Q,h₂,base_scale]
  · rw [map_nsmul,nsmul_eq_mul,norm_mul,Nat.cast_pow,Nat.cast_ofNat,norm_pow,
      FiveTermTwo.norm_two,pow_add,mul_comm ((1/2:ℝ)^j)]
    exact mul_le_mul_of_nonneg_left h₃
      (show 0≤((1/2:ℝ)^r) by positivity)
  intro σ
  change (2:ℕ)^r • ((y-Y) σ n)=actHom (m:k) σ _-_
  rw [h₄,map_nsmul,smul_sub]
  rfl

end ReciprocalSums.DescentCohomology.Bank.FiniteRow
