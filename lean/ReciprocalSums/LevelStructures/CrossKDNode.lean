import ReciprocalSums.Descent.QuadraticPairs.Bare
import ReciprocalSums.Descent.QuadraticPairs.Basis
import ReciprocalSums.DescentConditions.CrossDRam
import ReciprocalSums.DescentConditions.CrossDWeave

/-! Only the dyadic coordinate chart uses the Legendre parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (two_norm)
open CM Filter Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
variable {m ε:ℚ} {K n h e:ℕ} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
    {Z:Points (m:C)→+C} {f:G} {x:L} {I:Type} [AddCommGroup I]
    {V:I→Geom (m:k)} {d:I}

variable {J:ℕ}
section
variable [Fintype I]
theorem node_osc_bound (s:Depth (m:C) J) (hZ:NormalLog (m:=m) Z)
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {d:I→Geom (m:k)} (w:I→ℕ) {r:I→I} (hd:∀i,d (r i)= -d i)
    {P:Geom (m:k)} (hp:(2:ℕ)^e • P=0)
    (hf:∀σ∈inertia,σ ζ=ζ→
      (∑i,w i • (act (m:k) σ (d i)-d i))=act (m:k) σ P-P)
    (ha:∀σ∈inertia,σ ζ= -ζ→
      (∑i,w i • (act (m:k) σ (d (r i))-d i))=act (m:k) σ (-P)-P) :
    (1/2:ℝ)^(n+2)*‖∑i,(w i:C)*Z (local_view m (((2:ℕ)^e) • d i))‖≤(1/2:ℝ)^e*(1/2):=by
  let Q:=osc m d w-P
  have hQ:thin m ((2:ℕ)^(n+2) • Q):=by
    apply node_ram_thin s hζ
    · intro σ hσ h
      have hh:=hf σ hσ h
      change (∑i,w i • (act (m:k) σ (d (id i))-d i)) = act (m:k) σ P-P at hh
      rw [osc_mark w σ id] at hh
      change actHom (m:k) σ (osc m d w)-_ = actHom (m:k) σ P-P at hh
      change actHom (m:k) σ (osc m d w-P)=_
      rw [map_sub,sub_eq_sub_iff_sub_eq_sub.mp hh]
    intro σ hσ h
    have hh:=ha σ hσ h
    rw [osc_mark w σ r,show d ∘ r= -d from funext hd,osc_neg] at hh
    change actHom (m:k) σ (-osc m d w)-osc m d w=actHom (m:k) σ (-P)-P at hh
    change actHom (m:k) σ (osc m d w-P)= -(osc m d w-P)
    rw [map_neg,map_neg] at hh
    have hh':=sub_eq_sub_iff_sub_eq_sub.mp hh
    rw [map_sub,←hh']
    abel
  have H:((2:ℕ)^e) • Q=∑i,w i • ((2:ℕ)^e • d i):=by
    rw [show Q=osc m d w-P from rfl,smul_sub,hp,sub_zero,osc,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _=>smul_comm _ _ _
  have h:‖Z (local_view m (((2:ℕ)^e) • (((2:ℕ)^(n+2)) • Q)))‖≤(1/2:ℝ)^e*(1/2):=by
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,two_norm]
    exact mul_le_mul_of_nonneg_left ((small_isometry hZ hQ).1.le.trans hQ.2) (by positivity)
  rw [smul_comm,H,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    norm_mul,norm_pow,two_norm] at h
  simp only [map_sum,map_nsmul,nsmul_eq_mul] at h ⊢
  exact h
theorem node_cloud_bound (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) {a:ZMod (2^n)→I→O} (hc:CloudLog m g ζ Z f x h d V a)
    (sample:Depth (m:C) J) (hZ:NormalLog (m:=m) Z)
    {D:I→Geom (m:k)} (w:I→ℕ) {r:I→I} (hd:∀i,D (r i)= -D i)
    (hV:∀i,(2:ℕ)^e • D i=V i)
    {P:Geom (m:k)} (hp:(2:ℕ)^e • P=0)
    (hf:∀σ∈inertia,σ ζ=ζ→
      (∑i,w i • (act (m:k) σ (D i)-D i))=act (m:k) σ P-P)
    (ha:∀σ∈inertia,σ ζ= -ζ→
      (∑i,w i • (act (m:k) σ (D (r i))-D i))=act (m:k) σ (-P)-P) :
    (2:O)^e ∣ (2:O)^(2*(n+2)) * (∑i,(w i:O)*principal a i):=by
  have h := node_osc_bound sample hZ hζ w hd hp hf ha
  simp only [hV] at h
  have hh:=mul_le_mul_of_nonneg_left (hc.project s hζ hx w)
    (show 0≤(1/2:ℝ)^(n+2) by positivity)
  rw [←mul_assoc,←pow_add,←two_mul] at hh
  have hn : ‖(2:O)‖=(1/2:ℝ) := by simpa using PadicInt.norm_p (p:=2)
  have hq:= (hh.trans h).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  apply Ideal.mem_span_singleton.mp
  rw [show (2:O)=((2:ℕ):O) from rfl,←PadicInt.norm_le_pow_iff_mem_span_pow,
    Nat.cast_ofNat,Nat.cast_ofNat,norm_mul,norm_pow,hn,zpow_neg,zpow_natCast,
    ←inv_pow,←one_div]
  exact hq
end
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Axis)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Kernel
variable {s:G→I} {r:I}
lemma node_section_lift (sample:Depth (m:C) J) (hs:Axis s r ζ)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z) :
    ∃P:I→Geom (m:k), (∀i,thin m (P i)) ∧
      (∀σ i,act (m:k) σ (P i)=P (i+s σ)) ∧
      ∀i,evaluate2 (sectionAt s g f x h ζ i)=Z (local_view m (P i)):=by
  choose P hp using fun i=>(node_log_exp sample hZ (ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Kernel.bound hζ s g hx i)).exists
  refine ⟨P,fun i=>(hp i).1,fun σ i=>?_,fun i=>(hp i).2.symm⟩
  apply node_thin_unique sample hZ (thin_move σ (hp i).1) (hp _).1
  rw [←log_action hZ (hp i).1 (hp i).2.symm,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Kernel.transport hs mark hζ hf hfix hd hx,(hp _).2]


end ReciprocalSums.CrossDyad.Node
end
