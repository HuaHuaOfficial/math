import ReciprocalSums.DescentCohomology.CTMirror
import ReciprocalSums.Descent.CenterWindow

/-!
# The finite ordinary window detects the very same rational point

Only an upper bound on ordinary dimension at depth one is used. The
one-sided reciprocity test can use the conjugate class. In particular
no equality of modular parametrizations with opposite level structure
is needed. This is a receiver, not an assertion of arithmetic duality.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.Selmer AddCommGroup Horizontal PowerSeries Module
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {m ε:ℚ} {K:ℕ} {χ:Quad ℚ}

/-- No transfer or comparison of abstract Selmer ranks is required. -/
theorem System.HKummer.torsion {D:System} {P:D.A} {g:Tate (D.HSel χ)}
    (h:D.HKummer χ P g) (ht:IsOfFinAddOrder P) : g=0 := by
  obtain ⟨a,ha,hk⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hz:a • g=0 := by
    apply tate_ext
    intro n
    obtain ⟨R,f,hR,hf,hx⟩:=h n
    change a • g (dyadicModuleEquiv (denominator n))=0
    rw [←hx,←map_nsmul]
    refine (D.hcls_zero χ _).mpr ⟨a • R,mem_primaryComponent.mpr ⟨n,?_⟩,?_⟩
    · rw [smul_comm,hR,hk]
    change D.hdiff χ (a • R)=a • f.val
    rw [hf,map_nsmul]
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩:=dyadic_div (a:=a) (Nat.cast_ne_zero.mpr ha.ne') x
  rw [Nat.cast_smul_eq_nsmul,map_nsmul]
  exact DFunLike.congr_fun hz y

theorem sample_of_detected {P:Points m} {g:Tate ((ordinary m).HSel χ)}
    (sm:Sample K ε m) (hg:(ordinary m).HKummer χ (ReciprocalSums.Selmer.base m P) g) (h:g≠0) :
    ¬IsOfFinAddOrder P ∧ finrank ℤ (Points m)=1 ∧ HasNegativeX m := by
  have hn:¬IsOfFinAddOrder P:=by
    intro hp
    obtain ⟨a,ha,hj⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
    apply h
    apply hg.torsion
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨a,ha,?_⟩
    let i:Points m→+Geom m:=ReciprocalSums.Selmer.pointHom (ReciprocalSums.Selmer.ι ℚ) rfl
    change a • i P=0
    rw [←map_nsmul,hj,map_zero]
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,he,hf,-⟩:=sm.gates
  have hr:=hf.mpr ⟨P,hn⟩
  exact ⟨hn,hr,he.mpr hr⟩

namespace Window

variable {C:Type} [AddCommGroup C] [Module k C]
variable [Module (PowerSeries k) C] [IsScalarTower k (PowerSeries k) C]
    {H:Submodule k C} [FiniteDimensional k H] {n:ℕ}
    {f:Tape} {D:Sheet O}

theorem order_reverse (f:Tape) :
    order (up (turn f))=order (up f) := by
  obtain ⟨v,hv,he⟩:=turn_associated up unit_up f
  rw [he,order_mul,order_zero_of_isUnit hv,zero_add]

/-- The order equality is the one delivered by the horizontal
comparison. Finite length forces the common (possibly a priori
infinite) measured order to be finite. -/
theorem detect (W:ℕ→Submodule k C) [∀i,FiniteDimensional k (W i)]
    (h0:finrank k (W 0)=0) (h1:finrank k (W 1)≤1)
    (at0:∀i,W (i+1) →ₗ[k] W 1)
    (cover:∀i,∀x:W (i+1),at0 i x=0 → x.val∈W i)
    (stable:∀x∈W n,∀v:PowerSeries k,v • x∈W n)
    (L Q:C→ₗ[k]PowerSeries k) (z:W (n+1))
    (hr:order (L z.val)=order (up f))
    (compat:∀v:PowerSeries k,X^(n+1)∣L (v • z.val)-v*L z.val)
    (strict:∀x∈H,X^(n+1)∣L x)
    (ordinarySide:∀x∈H,X^(n+1)∣Q x → x∈W n)
    (reciprocity:∀x∈H,X^(n+1)∣Q x*up (turn f))
    (length:order (up (constantCoeff D))≤(finrank k H:ℕ∞))
    (hD:order (up (constantCoeff D))=(2:ℕ) • order (up f)) :
    at0 n z≠0 := by
  rw [hD,two_smul] at length
  have ht:order (up f)≠⊤ := by
    intro he
    simp [he] at length
  let r:ℕ:=(order (up f)).toNat
  have he:order (up f)=r:=(ENat.natCast_toNat ht).symm
  rw [he,←Nat.cast_add] at length
  exact nonzero W h0 h1 at0 cover stable L Q z (hr.trans he)
    ((order_reverse f).trans he) compat strict ordinarySide reciprocity (by exact_mod_cast length)

theorem at_same_point {P:Points m} {g:Tate ((ordinary m).HSel χ)}
    (sm:Sample K ε m) (hg:(ordinary m).HKummer χ (ReciprocalSums.Selmer.base m P) g)
    {W:Type} [AddCommGroup W] [Module k W]
    (j:W→ₗ[k] RationalTate k ((ordinary m).HSel χ)) (hj:Function.Injective j)
    {z:W} (hz:z≠0) (a:k) (he:j z=a • ((1:k) ⊗ₜ[O] g)) :
    ¬IsOfFinAddOrder P ∧ finrank ℤ (Points m)=1 ∧ HasNegativeX m := by
  apply sample_of_detected sm hg
  intro h
  apply hz
  apply hj
  rw [he,h,TensorProduct.tmul_zero,smul_zero,map_zero]

end Window
end ReciprocalSums.EllipticCurves.Center
end
