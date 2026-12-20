import ReciprocalSums.LocalRamification.RamThin
import ReciprocalSums.DescentCohomology.CTRamLog

/-! A projected Kummer relation leaves an actual algebraic division
point fixed by the kernel and negated by the half turn.  This permits
the uniform ramified small-log estimate with no tame height loss. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (two_norm)
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "A" => PadicAlgCl 2
variable {m ε:ℚ} {K n e:ℕ} {ζ:A} {I:Type} [Fintype I]
    {Z:Points (m:C)→+C}

def osc (m:ℚ) (d:I→Geom (m:k)) (w:I→ℕ) : Geom (m:k):=∑i,w i • d i

lemma osc_mark {d:I→Geom (m:k)} (w:I→ℕ) (σ:G) (r:I→I) :
    ∑i,w i • (act (m:k) σ (d (r i))-d i)=
      act (m:k) σ (osc m (d ∘ r) w)-osc m d w:=by
  change ∑i,w i • (actHom (m:k) σ (d (r i))-d i)=
    actHom (m:k) σ _-_
  simp only [osc,Function.comp_apply,smul_sub,Finset.sum_sub_distrib,map_sum,map_nsmul]

lemma osc_neg (w:I→ℕ) (d:I→Geom (m:k)) :
    osc m (-d) w= -osc m d w:=by simp [osc,Finset.sum_neg_distrib]

theorem osc_bound (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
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
    apply ram_thin s hζ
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
end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end


/-! Extract one signed coordinate of a genuine ramified sum.  The
difference of the two inverse characters vanishes on nonunits, so no
orthogonality statement about imprimitive Gauss sums is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.High
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open CM
open CM.Tate (R two_norm sub_norm_le add_norm_le)
open ReciprocalSums.Selmer Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "A" => PadicAlgCl 2
variable {n:ℕ} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}

def cloud (g:ZMod (2^n)→G) (ζ:A) (b:ZMod (2^n)→L) : A:=
  ∑t,(b t:A)*g t (ζ+ζ⁻¹)
def flash (ψ:AddChar (R n) C) (b:ZMod (2^n)→L) (x:R n) : C:=
  ∑v:Tate.U n,toC (b (Dyadic.digit n v))*ψ (x*v)

theorem measure {ψ:AddChar (R n) C} (hp:ψ.IsPrimitive) (b:ZMod (2^n)→L)
    (u:Tate.U n) :
    (∑x:R n,flash ψ b x * ψ (-(x*(u:R n)))) =
      Fintype.card (R n)*toC (b (Dyadic.digit n u)):=by
  unfold flash
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (y:Tate.U n):
      (∑x:R n,toC (b (Dyadic.digit n y))*ψ (x*y)*ψ (-(x*(u:R n)))) =
      toC (b (Dyadic.digit n y))*if y=u then (Fintype.card (R n):C) else 0:=by
    simp_rw [mul_assoc,←AddChar.map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
    rw [←Finset.mul_sum,AddChar.sum_mulShift _ hp]
    simp only [sub_eq_zero,Units.val_inj,Nat.cast_ite,Nat.cast_zero]
  simp_rw [h]
  simp [mul_comm]

theorem Mark.cloud_full (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (b:ZMod (2^n)→L) :
    cloud g ζ b=∑v:Tate.U n,(b (Dyadic.digit n v):A)*ζ^(v:R n).val:=by
  let ψ:AddChar (R n) A:=AddChar.zmodChar _ hζ.pow_eq_one
  let F:=fun v:Tate.U n=>(b (Dyadic.digit n v):A)*ψ v
  suffices h:cloud g ζ b=∑v,F v from h
  have hh:(∑v,F v)=∑t,(F (u t)+F (-u t)):=by
    calc
      _=∑v,∑t:ZMod (2^n),if Dyadic.digit n v=t then F v else 0:=by simp
      _=_:=by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _=>?_
        apply evaluate2.injective
        rw [map_sum,map_add]
        simp only [apply_ite evaluate2,map_zero]
        simpa only [s.index t] using Tate.sum_digit (u t) (fun v=>evaluate2 (F v))
  rw [hh]
  refine Finset.sum_congr rfl fun t _=>?_
  have hu:Dyadic.digit n (-u t)=t:=
    ((Tate.digit_fibre (-u t) (u t)).mpr (.inr rfl)).trans (s.index _)
  dsimp only [F]
  rw [hu,s.index,Units.val_neg,AddChar.map_neg_eq_inv,map_add,map_inv₀,s.root,
    ←mul_add]
  rfl

theorem Mark.norm_flash (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (b:ZMod (2^n)→L) {x:R n} (hh:IsUnit x) :
    ‖flash (branch hζ) b x‖=‖evaluate2 (cloud g ζ b)‖:=by
  have ho:Odd x.val:=by
    have h:¬2∣x.val := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two
      (show 0<n+2 by omega)).mp (by rw [ZMod.natCast_zmod_val];exact hh)
    exact Nat.not_even_iff_odd.mp (fun ht=>h (even_iff_two_dvd.mp ht))
  obtain ⟨γ,hγ,he⟩:=spin hζ _ ho
  rw [←gal_norm γ,s.cloud_full hζ,map_sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _=>?_
  rw [map_mul γ,in_L.mp (b (Dyadic.digit n v)).property _ hγ,map_pow γ,he,←pow_mul,
    map_mul evaluate2,map_pow evaluate2]
  have hm:branch hζ (x*v)=evaluate2 ζ^(x.val*(v:R n).val):=by
    rw [←AddChar.zmodChar_apply' (hζ.map_of_injective evaluate2.injective).pow_eq_one,
      Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    try rfl
  rw [hm]
  try rfl

lemma unit_at (ψ:AddChar (R n) C) (x:R n) : ‖ψ x‖=1:=by
  have he : (ψ x)^(2^(n+2):ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero,
      zero_mul,AddChar.map_zero_eq_one]
  have h:=congrArg (fun z:C=>‖z‖) he
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^(n+2)≠0)).mp (h.trans (one_pow _).symm)

lemma total_le {ι:Type} (v:ι→C) {r:ℝ} (hr:0≤r)
    (h:∀i,‖v i‖≤r) (S:Finset ι) : ‖∑i∈S,v i‖≤r:=by
  induction S using Finset.induction_on with
  | empty=>simpa using hr
  | insert i S hi ih=>rw [Finset.sum_insert hi];exact add_norm_le (h i) ih

theorem Mark.extract (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (b:ZMod (2^n)→L) :
    (1/2:ℝ)^(n+2)*‖toC (b 0-b (Dyadic.digit n (Tate.flip n)))‖ ≤
      ‖evaluate2 (cloud g ζ b)‖:=by
  have h:=(congrArg₂ (·-·) (measure (branch_primitive hζ) b 1)
    (measure (branch_primitive hζ) b (Tate.flip n)))
  rw [←Finset.sum_sub_distrib,←mul_sub,←map_sub,
    show Dyadic.digit n 1=0 from (Dyadic.digit_kernel _ _).mpr (.inl rfl),
    show Fintype.card (R n)=2^(n+2) from ZMod.card _,
    Nat.cast_pow,Nat.cast_ofNat] at h
  have e:=congrArg norm h
  rw [norm_mul,norm_pow,two_norm] at e
  rw [←e]
  refine total_le _ (norm_nonneg _) ?_ _
  intro x
  rw [←mul_sub,Units.val_one,mul_one]
  by_cases hx:IsUnit x
  · rw [norm_mul,s.norm_flash hζ b hx]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_norm_le
      (unit_at _ _).le (unit_at _ _).le)
  rw [Tate.nonunit hx,sub_self,mul_zero,norm_zero]
  exact norm_nonneg _

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.High
end
