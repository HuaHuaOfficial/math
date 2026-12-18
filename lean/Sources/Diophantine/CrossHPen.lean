import DotsCrossHPaired
import DotsCrossHCalibrate
import ReceiverSplitLanding

/-! The actual divided row and its integral autocorrelation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open Filter IsUltrametricDist CM.AxisPair
open CM.AxisPair.Ray (Pen Row corr corr_sign sum_below gram)
open scoped Topology
namespace Ray
local notation "K₂" => ℂ_[2]
variable {n:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂} {v:cutGroup χ→M (n+1)}
    {W:Type} [Field W] [NumberField W] {α β δ:ℚ}
    {a:ClassGroup (𝓞 W)→ℤ_[2]}
    {Y:CM.Disk (𝓞 W) (n+1)→Geom α β} {G:Geom α β→+K₂}
    {x:M (n+1)→AA} {r:ℝ}

theorem Calibrated.row (hc:Calibrated ρ δ G)
    (h:∀g:cutGroup χ,Shift (coord a) Y g (v g))
    (hb:∀j, ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1) :
    Row ρ v (groupAt a (G ∘ Y)) := by
  refine ⟨fun k t=>∑j,if coord a j=t then fraction k δ (Y j) else 0,?_,?_⟩
  · intro k g t
    obtain ⟨τ,hτ⟩ := h g
    dsimp only
    rw [map_sum]
    conv_rhs => rw [←Equiv.sum_comp τ]
    refine Finset.sum_congr rfl (fun i _=>?_)
    simp only [(hτ i).1,add_left_inj,apply_ite,fraction_move,(hτ i).2,map_zero]
    by_cases hi:coord a i=t <;> simp [hi]
  intro t
  simp only [map_sum,apply_ite,map_zero,groupAt,Function.comp_apply]
  refine tendsto_finsetSum _ (fun i _=>?_)
  by_cases hi:coord a i=t
  · simp only [hi,ite_true]
    exact (hc _ (hb i)).1
  · simp only [hi,ite_false]
    exact tendsto_const_nhds

theorem Calibrated.bdd (hc:Calibrated ρ δ G)
    (hb:∀j, ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1) :
    Bdd (groupAt a (G ∘ Y)) := by
  intro t
  apply sum_below _ _ zero_le_one
  intro j _
  split_ifs
  · exact hc.bounded (hb j)
  · simp

theorem half_spectrum (h:ReverseSign (corr (groupAt a (G ∘ Y))))
    {η:AddChar (ZMod (2^(n+1))) K₂} {ζ:AddChar (R (n+1)) K₂}
    (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) :
    paired η ζ a G Y =
      ∑t∈Finset.range (2^n), η (t:M (n+1)) * corr (groupAt a (G ∘ Y)) (t:M (n+1)) := by
  let Z := groupAt a (G ∘ Y)
  let F := fun t=>η t * corr Z t
  have h₁ : (∑t,F t)=2 * paired η ζ a G Y := by
    dsimp only [F,corr,Z]
    rw [gram,←spectral_pair (Nat.succ_pos n) hη hζ]
    have h₂ : n+1+2=n+2+1 := by omega
    rw [h₂,pow_succ (2:K₂) (n+2),mul_assoc,inv_mul_cancel_left₀ (by norm_num)]
  have h₂ : (∑t,F t)=∑t∈Finset.range (2^(n+1)),F (t:M (n+1)) := by
    refine Finset.sum_bij (fun t _=>t.val) (fun t _=>Finset.mem_range.mpr t.val_lt)
      (fun t _ u _ h=>ZMod.val_injective _ h) (fun t ht=>?_) (fun t _=>by rw [ZMod.natCast_zmod_val])
    exact ⟨(t:M (n+1)),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)⟩
  have ht (t:ℕ) : F ((t+2^n:ℕ):M (n+1))=F (t:M (n+1)) := by
    dsimp only [F,Z]
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,AddChar.map_add_eq_mul,half_neg hη,h]
    ring
  rw [h₂,show Finset.range (2^(n+1))=Finset.range (2^n+2^n) by rw [pow_succ,mul_two],
    Finset.sum_range_add] at h₁
  simp_rw [Nat.add_comm (2^n),ht] at h₁
  rw [←two_mul] at h₁
  exact (mul_left_cancel₀ (by norm_num:(2:K₂)≠0) h₁).symm

theorem pen_primitive (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hc:Calibrated ρ δ G) (hmove:∀g:cutGroup χ,Shift (coord a) Y g (v g))
    (hb:∀j, ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1)
    (ha:ReverseSign (groupAt a (G ∘ Y))) {c:ℕ}
    (hcut:Cut (groupAt a (G ∘ Y)) c (2^n)) (h₀:2*c<2^n) :
    ∃b:M (n+1)→ℤ_[2], ReverseSign (fun t=>incl (b t)) ∧
      Cut (fun t=>incl (b t)) (2*c) (2^n) ∧
      ∀ (η:AddChar (ZMod (2^(n+1))) K₂) (ζ:AddChar (R (n+1)) K₂),
        η.IsPrimitive → ζ.IsPrimitive → paired η ζ a G Y =
        ∑i∈Finset.range (2^n),η (i:M (n+1)) * incl (b (i:M (n+1))) := by
  have hy := hc.row hmove hb
  have hB := hc.bdd (a:=a) hb
  choose b hq using d.corr_rat h hy ha hB hcut (by omega)
  refine ⟨b,?_,?_,fun η ζ hη hζ=>?_⟩
  · simp only [hq]; exact corr_sign ha
  · simp only [hq]; exact d.corr_cut h hy ha hB hcut h₀
  · simp only [hq]; exact half_spectrum (corr_sign ha) hη hζ

end Ray
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Ray.Calibrated.row
#print axioms DotsLift.CrossPrime.Triad.Ray.Calibrated.bdd
#print axioms DotsLift.CrossPrime.Triad.Ray.half_spectrum
#print axioms DotsLift.CrossPrime.Triad.Ray.pen_primitive
