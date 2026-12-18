import DotsCTRowLog
import DotsCTLocalPrice

/-!
# Weighting and true arithmetic labels

The Fourier transform of a trace-one normal generator is always
a unit, including when geometric addresses are non-surjective. Thus
only the explicit Euler polynomial remains to be paid. No inversion
of that polynomial over an integral group algebra is made here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer CM.AxisPair G5.AstraFrob Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {B D J:Type} [AddCommGroup B] [Fintype B] [AddCommGroup D] [Fintype D] [Fintype J]
variable {x:L} {h:ℕ} {z:C}

def phase (g:G) (x:L) (h:ℕ) (z:C) := form g x h (fun j=>z^j) 0

theorem phase_next (hh:0<h) (hx:atStep g h x=x) (hz:z^h=1) (j:ℕ) :
    z*form g x h (fun i=>z^i) (j+1)=form g x h (fun i=>z^i) j := by
  obtain ⟨h,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hh.ne'
  unfold form
  rw [mul_sum,sum_range_succ,
    sum_range_succ' (fun i=>toC (atStep g (j+i) x)*z^i)]
  rw [add_assoc j 1 h,add_comm 1 h,step_back hx,
    mul_left_comm z _ (z^h),←pow_succ',hz,pow_zero,add_zero]
  congr 1
  refine sum_congr rfl fun i _=>?_
  rw [add_assoc,add_comm 1 i,mul_left_comm z,←pow_succ']

theorem phase_unit (n:ℕ) (hx:Normal g (2^n) x) (hz:z^(2^n:ℕ)=1) (hu:‖z‖=1) :
    ‖phase g x (2^n) z‖=1 := by
  let f:ℕ→C:=fun i=>z^i
  have hs (j:ℕ):‖form g x (2^n) f j‖=‖phase g x (2^n) z‖:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [←ih,←phase_next (by positivity) hx.fixed hz j,norm_mul,hu,one_mul]
  have he:=isometry n hx f (norm_nonneg _)
    (fun j _=>(hs j).le) 0 (by positivity)
  refine le_antisymm (bound_form hx.unit.le g f zero_le_one
    (fun i _=>by simp [f,norm_pow,hu]) 0) ?_
  simpa [f] using he

theorem phase_total (hx:Normal g h x) : phase g x h 1=1 := by
  simpa only [phase,form,zero_add,total,map_sum,one_pow,mul_one,map_one] using
    congrArg toC hx.trace

def pulse (c:B→k) : B→C := fun i=>toC (algebraMap k L (c i))

theorem weave_weight (g:G) (x:L) (h:ℕ) (d:B) (c:B→k) (η:AddChar B C) :
    weighted η id (toC ∘ weave g x h d c)=
      phase g x h (η d)*weighted η id (pulse c) := by
  unfold weighted weave cluster phase form pulse
  simp only [Function.comp_apply,id,map_sum,map_mul,zero_add]
  conv_lhs => simp only [mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun j _=>?_
  rw [mul_sum]
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight (j•d))]
  refine sum_congr rfl fun i _=>?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
  ring

def branchMap (h:Splits χ) (a:GI) (u:cutGroup χ→*Multiplicative B) :
    G→*Multiplicative B where
  toFun := localShift h a u
  map_one' := by
    have he:(⟨_,cut_send h a 1⟩:cutGroup χ)=1:=Subtype.ext (by simp [send])
    rw [localShift,he,map_one]
  map_mul' σ τ := by
    have he:(⟨_,cut_send h a (σ*τ)⟩:cutGroup χ)=⟨_,cut_send h a σ⟩*⟨_,cut_send h a τ⟩:=by
      apply Subtype.ext
      change send a (σ*τ)=send a σ*send a τ
      unfold send
      rw [map_mul]
      group
    rw [localShift,localShift,localShift,he,map_mul]

variable {Z:Points (m:C)→+C} {logG:Geom m→+C}
variable {u:cutGroup χ→*Multiplicative B} {Y:B→Geom m}

theorem billed_weight (s:Sample K ε m) (h:Splits χ) (a:GI) (hg:cyclo 2 g)
    (n:ℕ) (hx:Normal g (2^n) x) (hd:(2:ℕ)^n•(localShift h a u g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (hδ:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hY:∀w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd))
    (hu:∀w:cutGroup χ,AtInertia 2 w.val→u w=1)
    {c:B→k} (e:Billed (m:=m) g x n (branchMap h a u) Z (branchAt m a ∘ Y) c)
    (η:AddChar B C) :
    let d:=(localShift h a u g).toAdd
    let p:=phase g x (2^n) (η d)
    ‖p‖=1 ∧ euler (η (-d))≠0 ∧
    p * weighted η id (pulse c)=4*euler (η (-d))*(δ:C)*weighted η id (logG ∘ Y) := by
  intro d p
  have hz:(η d)^(2^n:ℕ)=1:=by
    rw [←AddChar.map_nsmul_eq_pow,show (2:ℕ)^n•d=0 from hd,AddChar.map_zero_eq_one]
  refine ⟨phase_unit n hx hz (char_finite η d).2,(char_finite η (-d)).1,?_⟩
  let w:cutGroup χ:=⟨send a g,cut_send h a g⟩
  have row (i:B) :
      toC (weave g x (2^n) d c i)=4*Evaluate w.val (Y i) logG δ := by
    have hi:Quiet χ (Y i):=by
      intro w hw
      simpa only [hu w hw,toAdd_one,add_zero] using hY w i
    let R:=stencil w.val (Y i)
    have he:toC (weave g x (2^n) d c i)=
        Z (local_view m (mark g (branchAt m a (Y i)))):=e i
    have ht:Tube.ball (1/2) (Tube.placePoint (emb a) m ((4:ℕ) • R)):=measured s h a hg hi
    have hh:=matches_ball s hδ hG hZ (P:=(4:ℕ) • R) ⟨ht.1,ht.2.trans (by norm_num)⟩
    rw [map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,mul_left_comm] at hh
    rw [he,←branch_mark,view_branch]
    exact hh.symm
  have hy:∀w:cutGroup χ,∃τ:Equiv.Perm B,∀i,
      id (τ i)=id i+(u w).toAdd ∧ act m w.val (Y i)=Y (τ i) :=
    fun w=>⟨Equiv.addRight (u w).toAdd,fun i=>⟨rfl,hY w i⟩⟩
  have act':weighted η id (fun i=>Evaluate w.val (Y i) logG δ)=
      euler (η (-d))*(δ:C)*weighted η id (logG ∘ Y):=
    polynomial_action w logG δ u id Y hy (AddMonoidHom.id B) η
  unfold p
  rw [←weave_weight,show 4*euler (η (-d))*(δ:C)*weighted η id (logG ∘ Y)=
    4*(euler (η (-d))*(δ:C)*weighted η id (logG ∘ Y)) by ring,←act']
  unfold weighted
  rw [mul_sum]
  refine sum_congr rfl fun i _=>?_
  rw [Function.comp_apply,row,mul_left_comm]

theorem billed_leaf (s:Sample K ε m) (h:Splits χ) (a:GI) (hg:cyclo 2 g)
    (n:ℕ) (hx:Normal g (2^n) x) (hd:(2:ℕ)^n•(localShift h a u g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (hδ:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hY:∀w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd))
    (hu:∀w:cutGroup χ,AtInertia 2 w.val→u w=1) :
    ∃c:B→k, (∀i,‖c i‖≤1/2) ∧
      Billed (m:=m) g x n (branchMap h a u) Z (branchAt m a ∘ Y) c ∧
      ∀η:AddChar B C,
                       let d:=(localShift h a u g).toAdd
                       let p:=phase g x (2^n) (η d)
                       ‖p‖=1 ∧ euler (η (-d))≠0 ∧
                       p * weighted η id (pulse c)=4*euler (η (-d))*(δ:C)*weighted η id (logG ∘ Y) := by
  have hv:Shift (branchMap h a u) (branchAt m a ∘ Y):=by
    intro σ i
    exact (branch_move a σ (Y i)).symm.trans
      (congrArg (branchAt m a) (hY ⟨_,cut_send h a σ⟩ i))
  have ht (σ:G) (hσ:σ∈inertia) : branchMap h a u σ=1 :=
    hu ⟨_,cut_send h a σ⟩ (local_inertia a hσ)
  obtain ⟨c,e,_⟩:=billboard s hg n hx ht hd hZ hv
  refine ⟨c,?_,e,billed_weight s h a hg n hx hd hZ hδ hG hY hu e⟩
  apply Encodes.small hx (show Encodes (m:=m) g x n (branchMap h a u) Z
    (mark g ∘ (branchAt m a ∘ Y)) c from e) hZ
  intro i
  apply small_mark s hg
  intro σ hσ
  simpa only [ht σ hσ,toAdd_one,add_zero] using hv σ i

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.phase_unit
#print axioms DotsCT.LocalTwo.Unram.Generator.phase_total
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_weight
#print axioms DotsCT.LocalTwo.Unram.Generator.billed_weight
#print axioms DotsCT.LocalTwo.Unram.Generator.billed_leaf
end

/-!
# Integral ground-ring correction for paired unramified Fourier coordinates

The two opposite resolvents of a compatible additive generator multiply
to a *single* norm-one factor coming from a compatible tower of ground
ring coefficients.  Individual resolvents need not descend.  The signed
Frobenius translation need not generate the full label group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver
open AstraSelmer CM.AxisPair G5.AstraFrob Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {x:L} {h:ℕ} {z:C}

def corr (g:G) (h:ℕ) (x:L) (j:ℕ) := total g h (x*atStep g j x)

theorem fixed_total (hx:atStep g h x=x) : run g (total g h x)=total g h x := by
  have he:atStep g 1=run g:=by rw [atStep,pow_one]
  rw [←he,total,map_sum]
  simp only [through,add_comm 1]
  have hs:=sum_range_succ' (fun i=>atStep g i x) h
  rw [sum_range_succ,hx,zero_step] at hs
  exact (add_right_cancel hs).symm

theorem corr_integral (hg:cyclo 2 g) (hx:Normal g h x) (j:ℕ) :
    ∃a:k, ‖a‖≤1 ∧ algebraMap k L a=corr g h x j := by
  have ht:atStep g h (x*atStep g j x)=x*atStep g j x := by
    rw [map_mul,hx.fixed,through,add_comm h j,step_back hx.fixed]
  obtain ⟨a,ha⟩:=descend hg (fixed_total ht)
  refine ⟨a,?_,ha⟩
  rw [←input_norm,ha]
  exact (total_le g h _).trans (by rw [map_mul,norm_mul,preserve,hx.unit,one_mul])

theorem corr_step (hx:atStep g (h+h) x=x) (j:ℕ) :
    corr g h (x+atStep g h x) j=corr g (h+h) x j+corr g (h+h) x (j+h) := by
  have he : (x+atStep g h x)*atStep g j (x+atStep g h x)=
       (x*atStep g j x+atStep g h (x*atStep g j x))+
       (x*atStep g (j+h) x+atStep g h (x*atStep g (j+h) x)) := by
    simp only [map_add,map_mul,through]
    rw [←add_assoc h j h,add_comm h j,add_assoc j h h,step_back hx]
    ring
  rw [corr,corr,corr,total_double,total_double,he]
  simp only [total,map_add,sum_add_distrib]

theorem rotate (hh:0<h) (hf:atStep g h x=x) (hz:z^h=1) (hu:‖z‖=1) (i:ℕ) :
    form g x h (fun j=>z^j) i=(z⁻¹)^i * phase g x h z := by
  have hz':z≠0:=norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  induction i with
  | zero => rw [pow_zero,one_mul];rfl
  | succ i ih =>
    apply mul_left_cancel₀ hz'
    rw [phase_next hh hf hz,ih,pow_succ',←mul_assoc,←mul_assoc z,
        mul_inv_cancel₀ hz',one_mul]

theorem product_corr (hh:0<h) (hx:atStep g h x=x) (hz:z^h=1) (hu:‖z‖=1) :
    (∑j∈range h,toC (corr g h x j) * z^j)=phase g x h z⁻¹ * phase g x h z := by
  simp only [corr,total,map_sum,sum_mul,map_mul,through]
  rw [sum_comm,show phase g x h z⁻¹=∑i∈range h,toC (atStep g (0+i) x)*(z⁻¹)^i from rfl,sum_mul]
  refine sum_congr rfl fun i _=>?_
  rw [zero_add,mul_assoc,←rotate hh hx hz hu]
  unfold form
  rw [mul_sum]
  exact sum_congr rfl fun j _=>mul_assoc _ _ _

def sampleRing (c:ℕ→k) (h:ℕ) (z:C) :=
  ∑j∈range h,toC (algebraMap k L (c j))*z^j

structure Corrects (g:G) (v:ℕ→L) (c:ℕ→ℕ→k) : Prop where
  integral : ∀n j, ‖c n j‖≤1
  identified : ∀n j,algebraMap k L (c n j)=corr g (2^n) (v n) j
  periodic : ∀n j,c n (j+2^n)=c n j
  down : ∀n j,c n j=c (n+1) j+c (n+1) (j+2^n)
  center : ∀n,∑j∈range (2^n),c n j=1
  tested : ∀n (z:C), z^(2^n:ℕ)=1 → ‖z‖=1 →
    sampleRing (c n) (2^n) z=phase g (v n) (2^n) z⁻¹ * phase g (v n) (2^n) z ∧
    ‖sampleRing (c n) (2^n) z‖=1

variable {v:ℕ→L}

theorem corrected (hg:cyclo 2 g) (hv:Compatible g v) : ∃c:ℕ→ℕ→k, Corrects g v c := by
  choose c hc hcr using fun n j=>corr_integral hg (hv.2 n).1 j
  have htest (n:ℕ) (z:C) (hz:z^(2^n:ℕ)=1) (hu:‖z‖=1) :
      sampleRing (c n) (2^n) z=phase g (v n) (2^n) z⁻¹ * phase g (v n) (2^n) z := by
    simp only [sampleRing,hcr]
    exact product_corr (by positivity) (hv.2 n).1.fixed hz hu
  refine ⟨c,hc,hcr,?_,?_,?_,?_⟩
  · intro n j
    apply (algebraMap k L).injective
    simp only [hcr,corr,step_back (hv.2 n).1.fixed]
  · intro n j
    apply (algebraMap k L).injective
    have hx:atStep g (2^n+2^n) (v (n+1))=v (n+1):=by
      rw [←mul_two,←pow_succ];exact (hv.2 (n+1)).1.fixed
    rw [map_add,hcr,hcr,hcr,pow_succ,mul_two,←corr_step hx,(hv.2 n).2]
  · intro n
    have e:=htest n 1 (one_pow _) norm_one
    simp only [sampleRing,one_pow,mul_one,inv_one,phase_total (hv.2 n).1] at e
    apply (algebraMap k L).injective
    apply toC.injective
    simpa only [map_sum,map_one] using e
  · intro n z hz hu
    refine ⟨htest n z hz hu,?_⟩
    rw [htest n z hz hu,norm_mul,phase_unit n (hv.2 n).1 hz hu,
      phase_unit n (hv.2 n).1 (by rw [inv_pow,hz,inv_one]) (by rw [norm_inv,hu,inv_one]),one_mul]

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.fixed_total
#print axioms DotsCT.LocalTwo.Unram.Generator.corr_integral
#print axioms DotsCT.LocalTwo.Unram.Generator.corr_step
#print axioms DotsCT.LocalTwo.Unram.Generator.product_corr
#print axioms DotsCT.LocalTwo.Unram.Generator.corrected
end