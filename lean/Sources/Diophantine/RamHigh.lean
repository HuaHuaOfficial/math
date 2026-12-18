import DotsRamBasis
import ReceiverSplitGauss

/-!
Actual local ramified generator in the *primitive* line.
We sum once over the sign quotient. No division by two is used, and no
claim about the imprimitive components of this generator is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver AstraSelmer
open DotsCurve.Center.Receiver.CM
open DotsCurve.Center.Receiver.CM.Tate (R two_norm)
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2

section

variable {n:ℕ} {ζ x:A₂}

/-- A local coordinate fixed by the kernel at this height has an actual
expansion over the unramified field; no degree hypothesis on the latter. -/
theorem landed
    (hx:∀g∈inertia,g ζ=ζ → g x=x) :
    x∈IntermediateField.adjoin L ({ζ}:Set A₂) := by
  let _ : IsAlgClosure L A₂:=⟨inferInstance,inferInstance⟩
  let K:IntermediateField L A₂ := IntermediateField.adjoin L {ζ}
  change x∈K
  rw [← InfiniteGalois.fixedField_fixingSubgroup K,IntermediateField.mem_fixedField_iff]
  intro g hg
  have hu:g.restrictScalars ℚ_[2]∈inertia := by
    intro j hj z hz
    have h:z∈L:=in_L.mpr (fun σ hσ=>hσ j hj z hz)
    exact g.commutes (⟨z,h⟩:L)
  have hle:ζ∈K:=IntermediateField.mem_adjoin_simple_self L ζ
  exact hx _ hu ((IntermediateField.mem_fixingSubgroup_iff K g).mp hg ζ hle)

theorem coordinate_bound (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (a:Fin (2^(n+1))→L) (hx:x=∑ j,(a j:A₂)*ζ^j.val) (j:Fin (2^(n+1))) :
    ‖toC (a j)‖ ≤ 2*‖evaluate2 x‖ := by
  rw [hx,map_sum]
  simp only [map_mul,map_pow]
  exact inverse_bound (radius hζ) a j

theorem independent (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (a:Fin (2^(n+1))→L) (hz:(∑ j,(a j:A₂)*ζ^j.val)=0) (j:Fin (2^(n+1))) :
    a j=0 := by
  have h:=coordinate_bound hζ a hz.symm j
  rw [map_zero,norm_zero,mul_zero] at h
  exact toC.injective ((norm_le_zero_iff.mp h).trans (map_zero _).symm)

theorem expansion (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:∀g∈inertia,g ζ=ζ → g x=x) :
    ∃a:Fin (2^(n+1))→L, x=∑ j,(a j:A₂)*ζ^j.val ∧
      ∀j,‖toC (a j)‖≤2*‖evaluate2 x‖ := by
  let K:IntermediateField L A₂ := IntermediateField.adjoin L {ζ}
  let B:=IntermediateField.adjoin.powerBasis (show IsIntegral L ζ from Algebra.IsIntegral.isIntegral ζ)
  let y:K:=⟨x,landed hx⟩
  have he:B.dim=2^(n+1) := by
    change (minpoly L ζ).natDegree=_
    rw [cyclotomic_minpoly hζ,← Polynomial.C_1,Polynomial.natDegree_X_pow_add_C]
  have hb : ∃a:Fin B.dim→L,x=∑ j,(a j:A₂)*ζ^j.val := by
    refine ⟨fun j=>B.basis.repr y j,?_⟩
    have h:=congrArg K.val (B.basis.sum_repr y)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl (fun j _=>?_))
    rw [B.basis_eq_pow,Algebra.smul_def,map_mul,map_pow]
    rfl
  rw [he] at hb
  obtain ⟨a,ha⟩:=hb
  exact ⟨a,ha,coordinate_bound hζ a ha⟩

theorem odd_expansion (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:∀g∈inertia,g ζ=ζ → g x=x)
    (ha:∀g∈inertia,g ζ= -ζ → g x= -x) :
    ∃a:Fin (2^(n+1))→L, x=∑ j,(a j:A₂)*ζ^j.val ∧
      (∀j,‖toC (a j)‖≤2*‖evaluate2 x‖) ∧ ∀j,Even j.val→a j=0 := by
  obtain ⟨a,he,hb⟩:=expansion hζ hx
  refine ⟨a,he,hb,?_⟩
  have hp:=minpoly.aeval L ζ
  rw [cyclotomic_minpoly hζ,map_add,map_pow,Polynomial.aeval_X,map_one] at hp
  obtain ⟨g,hg,hr⟩:=spin hζ (2^(n+1)+1) ⟨2^n,by ring⟩
  rw [pow_succ,eq_neg_of_add_eq_zero_left hp,neg_one_mul] at hr
  let c:=fun j:Fin (2^(n+1))=>a j + a j * (-1)^j.val
  have hz:(∑ j,(c j:A₂)*ζ^j.val)=0 := by
    calc
      _ = x + g x := by
        rw [he,map_sum,←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _=>?_)
        rw [map_mul,in_L.mp (a j).property g hg,map_pow,hr]
        change algebraMap L A₂ (a j+a j*(-1)^j.val) * ζ^j.val =
          algebraMap L A₂ (a j)*ζ^j.val + algebraMap L A₂ (a j)*(-ζ)^j.val
        rw [map_add,map_mul,map_pow,map_neg,map_one,neg_eq_neg_one_mul ζ,mul_pow]
        ring
      _ = 0 := by rw [ha g hg hr,add_neg_cancel]
  intro j hj
  have hh:=independent hζ c hz j
  unfold c at hh
  rw [hj.neg_one_pow,mul_one,←two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

#print axioms DotsCT.LocalTwo.Unram.independent
#print axioms DotsCT.LocalTwo.Unram.expansion
#print axioms DotsCT.LocalTwo.Unram.odd_expansion

end
namespace High
variable {n:ℕ} {ζ:A₂}

def branch (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) : AddChar (R n) K₂ :=
  AddChar.zmodChar _ (hζ.map_of_injective evaluate2.injective).pow_eq_one

theorem branch_primitive (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    (branch hζ).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root _ (hζ.map_of_injective evaluate2.injective)

def reading (g:ZMod (2^n)→Γ ℚ_[2]) (z:A₂) (θ:AddChar (ZMod (2^n)) K₂) : K₂ :=
  ∑ t,θ (-t) * evaluate2 (g t z)

structure Mark (ζ:A₂) (u:ZMod (2^n)→Tate.U n) (g:ZMod (2^n)→Γ ℚ_[2]) : Prop where
  index : ∀ t,Dyadic.digit n (u t)=t
  quiet : ∀ t,g t∈inertia
  root : ∀ t,g t ζ=ζ^(u t:R n).val

theorem realize (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (u:ZMod (2^n)→Tate.U n) (hu:∀t,Dyadic.digit n (u t)=t) :
    ∃g:ZMod (2^n)→Γ ℚ_[2], Mark ζ u g := by
  have hv (t:ZMod (2^n)) : Odd (u t:R n).val := by
    have he:= (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two
      (show 0<n+2 by omega) (a:=(u t:R n).val)).mp (by
        rw [ZMod.natCast_zmod_val];exact (u t).isUnit)
    exact Nat.not_even_iff_odd.mp (fun h=>he (even_iff_two_dvd.mp h))
  choose g hg hroot using fun t=>spin hζ (u t:R n).val (hv t)
  exact ⟨g,hu,hg,hroot⟩

theorem exists_mark (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    ∃u:ZMod (2^n)→Tate.U n,∃g:ZMod (2^n)→Γ ℚ_[2],Mark ζ u g := by
  choose u hu using Dyadic.digit_onto n
  exact ⟨u,realize hζ u hu⟩

variable {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→Γ ℚ_[2]}

private theorem fiber (s:Mark ζ u g) (G:Tate.U n→K₂) :
    (∑ v,G v)=∑ t,(G (u t)+G (-u t)) := by
  calc
    _ = ∑ v,∑ t:ZMod (2^n),if Dyadic.digit n v=t then G v else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      simpa only [s.index t] using Tate.sum_digit (u t) G

theorem Mark.value (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (θ:AddChar (ZMod (2^n)) K₂) :
    reading g (ζ+ζ⁻¹) θ=Tate.kernel θ (branch hζ) 1 := by
  unfold reading Tate.kernel
  rw [fiber s]
  refine Finset.sum_congr rfl (fun t _=>?_)
  have hu:Dyadic.digit n (-u t)=t:=
    ((Tate.digit_fibre (-u t) (u t)).mpr (.inr rfl)).trans (s.index _)
  have he : branch hζ (u t:R n)=(evaluate2 ζ)^(u t:R n).val :=
    AddChar.zmodChar_apply _ _
  rw [map_add,map_inv₀,s.root,map_add,map_inv₀,map_pow,
    Tate.char,Tate.char,s.index,hu,one_mul,one_mul,Units.val_neg,
    AddChar.map_neg_eq_inv,AddChar.map_neg_eq_inv,he,mul_add]

theorem Mark.scalar (s:Mark ζ u g) (z:A₂)
    (θ:AddChar (ZMod (2^n)) K₂) (a:L) :
    reading g ((a:A₂)*z) θ=toC a*reading g z θ := by
  rw [reading,reading,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _=>?_)
  rw [map_mul,(in_L.mp a.property) (g t) (s.quiet t),map_mul,mul_left_comm]
  rfl

private theorem norm_at {k:ℕ} (θ:AddChar (ZMod (2^k)) K₂) (x:ZMod (2^k)) :
    ‖θ x‖=1 := by
  have he : (θ x)^(2^k:ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero,
      zero_mul,AddChar.map_zero_eq_one]
  have h:=congrArg (fun z:K₂=>‖z‖) he
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^k≠0)).mp (h.trans (one_pow _).symm)

private theorem kernel_bound (θ:AddChar (ZMod (2^n)) K₂)
    (ψ:AddChar (R n) K₂) : ‖Tate.kernel θ ψ 1‖ ≤ 1 := by
  unfold Tate.kernel
  refine AxisPair.Ray.unit_sum _ (fun t=>?_) _
  rw [norm_mul,Tate.char,norm_at,norm_at,one_mul]

theorem Mark.pair (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {θ:AddChar (ZMod (2^n)) K₂} (hθ:θ.IsPrimitive) (hn:0<n) :
    reading g (ζ+ζ⁻¹) θ * reading g (ζ+ζ⁻¹) θ⁻¹=(2:K₂)^(n+2) := by
  rw [s.value hζ,s.value hζ]
  exact Tate.gauss_pair hn hθ (branch_primitive hζ)

theorem Mark.uniform (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {θ:AddChar (ZMod (2^n)) K₂} (hθ:θ.IsPrimitive) (hn:0<n) (a:L) :
    (1/2:ℝ)^(n+2)*‖toC a‖ ≤ ‖reading g ((a:A₂)*(ζ+ζ⁻¹)) θ‖ := by
  rw [s.scalar, norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hu:‖reading g (ζ+ζ⁻¹) θ⁻¹‖≤1 := by
    rw [s.value hζ]; exact kernel_bound _ _
  rw [←two_norm,←norm_pow,←s.pair hζ hθ hn,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

end High
end DotsCT.LocalTwo.Unram

#print axioms DotsCT.LocalTwo.Unram.High.exists_mark
#print axioms DotsCT.LocalTwo.Unram.High.Mark.value
#print axioms DotsCT.LocalTwo.Unram.High.Mark.pair
#print axioms DotsCT.LocalTwo.Unram.High.Mark.uniform
