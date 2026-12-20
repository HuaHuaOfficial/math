import ReciprocalSums.LevelStructures.CrossKFinite
import ReciprocalSums.Diophantine.FrobEquation

/-! Descent of the counted Frobenius equation through a possibly
non-rational geometric change of scale.  Its sign is retained twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EllipticCurves.Inert G5.CTSk
open scoped Classical

variable {p:ℕ} [fp:Fact p.Prime] {K:Type} [Field K] [CharP K p] {u v:ZMod p}

abbrev Space (K:Type) [Field K] {p:ℕ} [CharP K p] (u v:ZMod p) :=
  Points (subfield K u) (subfield K v)

theorem frame_map (K:Type) [Field K] [CharP K p] (u v:ZMod p) :
    (E (subfield K u) (subfield K v)).map (frobenius K p) =
      E (subfield K u) (subfield K v) := by
  have hf (x:ZMod p) : frobenius K p (subfield K x) = subfield K x := from_base K x
  ext <;> simp only [E,WeierstrassCurve.map,map_zero,map_neg,map_add,map_mul,hf]

def power (K:Type) [Field K] [CharP K p] (u v:ZMod p) : Space K u v →+ Space K u v :=
  pointHom (frobenius K p) (frame_map K u v)

theorem change_power (ho:p≠2) {t:K} (ht:t^2=subfield K u) (ht0:t≠0)
    (hx:subfield K u=t^2*1) (hy:subfield K v=t^2*subfield K (v/u))
    (P:Fiber K (v/u)) :
    let j: Fiber K (v/u) →+ Space K u v := (reframe ht0 hx hy).comp (legAs _)
    power K u v (j P) = quadraticChar (ZMod p) u • j (frob K (v/u) P) := by
  intro j
  have ht' := power_twist ho (subfield K) ht
  have hu:u≠0:=fun h=>pow_ne_zero 2 ht0 (ht.trans (by rw [h,map_zero]))
  cases P with
  | zero =>
    change (0:Space K u v) = quadraticChar (ZMod p) u • (0:Space K u v)
    rw [smul_zero]
  | some x y h =>
    rcases quadraticChar_dichotomy hu with hc|hc
    · rw [hc,one_smul]
      rw [hc,Int.cast_one,one_mul] at ht'
      apply (Affine.Point.some.injEq ..).mpr
      change (t^2*x)^p=t^2*x^p ∧ (t^3*y)^p=t^3*y^p
      rw [mul_pow,mul_pow,pow_right_comm _ 2 p,pow_right_comm _ 3 p,ht']
      exact ⟨rfl,rfl⟩
    rw [hc,neg_one_smul]
    rw [hc,Int.cast_neg,Int.cast_one,neg_one_mul] at ht'
    apply (Affine.Point.some.injEq ..).mpr
    change (t^2*x)^p=t^2*x^p ∧ (t^3*y)^p =
      (E (subfield K u) (subfield K v)).negY (t^2*x^p) (t^3*y^p)
    rw [neg_y,mul_pow,mul_pow,pow_right_comm _ 2 p,pow_right_comm _ 3 p,ht']
    constructor <;> ring

theorem counted_power [IsAlgClosed K] (hp:2<p) (hd:(E u v).Δ≠0) (R:Space K u v) :
    power K u v (power K u v R) + p • R = trace u v • power K u v R := by
  have hu:u≠0:=by intro h;exact hd (by simp [discriminant,h])
  have hv:v≠0:=by intro h;exact hd (by simp [discriminant,h])
  have he:v/u≠1:=by
    intro h
    have h' := (div_eq_one_iff_eq hu).mp h
    exact hd (by simp [discriminant,h'])
  have h16:(16:ZMod p)≠0:=fun h=>hd (by rw [discriminant,h];ring)
  have hbase:(ReciprocalSums.EllipticCurves.E (v/u)).Δ≠0:=by
    rw [ReciprocalSums.EllipticCurves.discriminant]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ (div_ne_zero hv hu)))
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm he)))
  have hleg:(ReciprocalSums.EllipticCurves.E (subfield K (v/u))).Δ≠0:=by
    have h := (map_ne_zero_iff _ (subfield K (ℓ:=p)).injective).mpr hbase
    simpa only [ReciprocalSums.EllipticCurves.discriminant,map_mul,map_pow,map_sub,map_one,map_ofNat] using h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (subfield K u) (show 0<2 by decide)
  have ht0:t≠0:=by
    intro h
    have h' := (map_ne_zero_iff _ (subfield K (ℓ:=p)).injective).mpr hu
    exact h' (by rw [←ht,h];norm_num)
  have hx : subfield K u=t^2*1 := by rw [ht,mul_one]
  have hy : subfield K v=t^2*subfield K (v/u) := by
    rw [ht,←map_mul,mul_div_cancel₀ _ hu]
  let j:Fiber K (v/u) →+ Space K u v := (reframe ht0 hx hy).comp (legAs _)
  obtain ⟨P,hP⟩ : ∃P,j P=R :=
    (reframe_bijective ht0 hx hy).surjective.comp (legAs_bijective _).surjective R
  have hn : p≠2 := by omega
  have hchange (Q:Fiber K (v/u)) : power K u v (j Q) =
      quadraticChar (ZMod p) u • j (frob K (v/u) Q) := change_power hn ht ht0 hx hy Q
  have hsq : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u = 1 := by
    rcases quadraticChar_dichotomy hu with h|h <;> rw [h] <;> norm_num
  rw [←hP,hchange,map_zsmul,hchange,←mul_smul,hsq,one_smul,
      ←map_nsmul,←map_add,ReciprocalSums.EllipticCurves.FrobProof.equation_all hp hleg,
      trace_reframe hn hd,map_zsmul,←mul_smul,mul_right_comm,hsq,one_mul]

end ReciprocalSums.CrossPrime.Triad.Series
