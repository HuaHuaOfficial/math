import DotsCTRidge

/-! # True unramified ordinary lifts at the split dyadic place

The cost 16 is paid only on the original point; it does not depend on
the height of the address, or require trivial Frobenius translation.
The lift can be taken coherently along any chain of address quotients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open WeierstrassCurve CM.AxisPair CM.AxisPair.Solving
open G5.AstraFrob
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {ε m:ℚ} {K:ℕ} {Z:Points (m:C)→+C}
variable {B:Type} [AddCommGroup B] [Fintype B] {t:G→*Multiplicative B}

theorem thin_total (s:Sample K ε m) {V:B→Geom (m:k)} (hV:∀i,thin m (V i)) :
    thin m (∑i,V i) := by
  simpa [Tr,Integral.pile] using thin_trace s (0:B→+B) hV 0

theorem rational_log (s:Sample K ε m) (hg:cyclo 2 g)
    (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) :
    thin m ((16:ℕ) • base (m:k) P) ∧
    ∃z:k, ‖z‖≤1/2 ∧ toC (algebraMap k L z)=Z (local_view m ((16:ℕ) • base (m:k) P)) := by
  let Q:Geom (m:k):=(16:ℕ) • base (m:k) P
  have he:mark g (base (m:k) P)=Q := by
    unfold mark Q
    rw [act_base,act_base]
    abel
  have hQ:thin m Q:=he ▸ small_mark s hg (P:=base (m:k) P) (fun σ _=>act_base σ P)
  have hf:∀σ:G,act (m:k) σ Q=Q := by
    intro σ
    change actHom (m:k) σ ((16:ℕ) • base (m:k) P)=_
    rw [map_nsmul]
    exact congrArg (fun x:Geom (m:k)=>(16:ℕ) • x) (act_base σ P)
  have hv:Shift (1:G→*Multiplicative (ZMod 1)) (fun _=>Q) := fun σ _=>hf σ
  obtain ⟨X,hX,ha⟩:=log_field (t:=1) hZ hv (fun _=>hQ) (fun _ _=>rfl)
  obtain ⟨z,hz⟩:=descend hg (x:=X 0) (by simpa using ha g 0)
  refine ⟨hQ,z,?_,by rw [hz]; exact hX 0⟩
  rw [←input_norm z,hz,hX,(small_isometry hZ hQ).1]
  exact hQ.2

theorem ordinary_lift (s:Sample K ε m) (hg:cyclo 2 g) (n:ℕ)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n • (t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (P:Points (m:k)) :
    ∃V:B→Geom (m:k),Shift t V ∧ (∀i,thin m (V i)) ∧
      ∑i,V i=(16:ℕ) • base (m:k) P := by
  obtain ⟨hp,z,hz,he⟩:=rational_log s hg hZ P
  obtain ⟨v,hv⟩:=tower hg
  let c:B→k:=fun i=>if i=0 then z else 0
  have hc (i:B):‖c i‖≤1/2:=by
    dsimp [c]
    split
    · exact hz
    · norm_num
  obtain ⟨V,⟨hs,hV,e⟩,_⟩:=encode s hg n (hv.2 n).1 ht hi hd hZ c hc
  refine ⟨V,hs,hV,thin_unique s hZ (thin_total s hV) hp ?_⟩
  have hsum:∑i,c i=z:=by simp [c]
  rw [map_sum,map_sum,←he,←hsum,←weave_total hv n (t g).toAdd c,map_sum]
  exact Finset.sum_congr rfl (fun i _=>(e i).symm)

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.thin_total
#print axioms DotsCT.LocalTwo.Unram.Generator.rational_log
#print axioms DotsCT.LocalTwo.Unram.Generator.ordinary_lift
