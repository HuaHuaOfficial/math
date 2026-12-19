import ReciprocalSums.DescentCohomology.CTBoarding
import ReciprocalSums.DescentCohomology.CTEcho
import ReciprocalSums.DescentCohomology.CTSpecialLimit

/-!
# Cancellation at a fixed genuine ramified root

The signed coordinate change, the arithmetic Frobenius phase, and
both inverse characters live on the identical pair of cyclic quotients.
The denominator paid below depends only on the fixed wild level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {n h N a:ℕ} {g:G} {v:ℕ→L} {r:ℕ→ℕ→k}
    {F:Sheet O} {Z:Pulse.Test h→K₂} {δ:ℚ}

def counter (n:ℕ) (δ:ℚ) : O := (2:O)^n*(δ.num:O)*(2:O)^(n+2)*2

theorem counter_clear (n:ℕ) (δ:ℚ) :
    Tate.incl (counter n δ)=Tate.incl (δ.den:O)*fee n δ := by
  simp only [counter,map_mul,map_pow,map_ofNat,←clear_rat,fee]
  ring

theorem prim_inverse {θ:Pulse.Test n} (ht:θ.IsPrimitive) : (θ⁻¹).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x hx
  rw [AddChar.inv_apply',inv_eq_one] at hx
  exact (AddChar.IsPrimitive.zmod_char_eq_one_iff _ ht _).mp hx

theorem two_reads {c:Oˣ} {ψ:AddChar (Tate.R (n+1)) K₂} (hψ:ψ.IsPrimitive)
    (u:Oˣ) (e:Corrects g v r) (d:I (n+1)×I h) (hd:(2:ℕ)^h • d=0)
    (x:I (n+1)×I h→O) (Y:Pulse.Test (n+1)→Pulse.Test h→K₂)
    (H:∀(θ:Pulse.Test (n+1)) (η:Pulse.Test h),θ.IsPrimitive →
      fee (n+1) δ * Y θ η =
        Pulse.phase c ψ θ*(phase g (v h) (2^h) (Pulse.duplex θ η d)*facet x θ η))
    {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive) (η:Pulse.Test h)
    {b:K₂} (hv:(2:K₂)^(n+1+2)*b=
      Y (inverseTest u θ) η*Y (inverseTest u θ)⁻¹ η⁻¹) :
    Tate.incl (counter (n+1) δ)^2*b =
      Tate.incl (δ.den:O)^2*(facet (beam u (e.both d)) θ η*
        (facet (beam u x) θ η * facet (beam u (reverseBoth x)) θ η)) := by
  have hp:=primitive_test u ht
  have hg:=Pulse.phase_pair c (Nat.succ_pos n) hψ hp
  rw [counter_clear,mul_pow,mul_assoc,facet_beam,facet_beam,facet_beam,
    facet_reverse,e.both_phase d hd]
  apply congrArg (Tate.incl (δ.den:O)^2*·)
  apply mul_left_cancel₀ (pow_ne_zero (n+1+2) (show (2:K₂)≠0 by norm_num))
  calc
    _=(fee (n+1) δ*Y (inverseTest u θ) η)*(fee (n+1) δ*Y (inverseTest u θ)⁻¹ η⁻¹) := by
      rw [mul_left_comm,hv]
      ring
    _=_ := by
      rw [H _ _ hp,H _ _ (prim_inverse hp),←Pulse.duplex_inv,AddChar.inv_apply',←hg]
      ring

theorem scalar_read {θ:Pulse.Test (n+1)} {π:RootRing O n→+*K₂}
    (h₂:(2:O)∈maximalIdeal O) (hπ:Ray.Positioned π θ) (d:O) :
    π (specialize h₂ n (C d))=Tate.incl d := by
  have hy:=specialize_polynomial h₂ n (Polynomial.C d)
  rw [Polynomial.coe_C] at hy
  rw [hy]
  exact hπ.2.1 d

theorem align {B:Type} [CommRing B] {σ:B→+*K₂} (hs:Function.Injective σ)
    (m₁ m₂:B) (J A P Q:I h→B)
    (he:∀η:Pulse.Test h,σ m₁ ^ 2*hear σ η J =
      σ m₂ ^ 2*(hear σ η A * (hear σ η P * hear σ η Q))) :
    wrap h ∣ C m₁^2*stamp J - C m₂^2*(stamp A*(stamp P*stamp Q)) := by
  have hu:(fun j=>m₁^2*J j)=(fun j=>m₂^2*pair A (pair P Q) j) := by
    apply heard hs
    intro η
    rw [hear_scale,hear_scale,hear_pair,hear_pair,map_pow,map_pow,he]
  have hm (x y:I h→B):reduce B h (stamp (pair x y))=
      reduce B h (stamp x)*reduce B h (stamp y):=by
    rw [←map_mul,reduce_iff]
    exact stamp_mul _ _
  have e:=congrArg (fun f:I h→B=>reduce B h (stamp f)) hu
  rw [←reduce_iff]
  simpa only [stamp_scale,map_mul,map_pow,hm] using e

theorem fit {c:Oˣ} {ψ:AddChar (Tate.R (n+1)) K₂} (hψ:ψ.IsPrimitive)
    (u:Oˣ) (e:Corrects g v r) (d:I (n+1)×I h) (hd:(2:ℕ)^h • d=0)
    (x:I (n+1)×I h→O) (Y:∀j:ℕ,Pulse.Test j→Pulse.Test h→K₂)
    (H:∀(θ:Pulse.Test (n+1)) (η:Pulse.Test h),θ.IsPrimitive →
      fee (n+1) δ * Y (n+1) θ η =
        Pulse.phase c ψ θ*(phase g (v h) (2^h) (Pulse.duplex θ η d)*facet x θ η))
    (H₀:SheetAt a N h Z (fun j θ η=>Pulse.mixedProduct Y j (inverseTest u θ) η) F)
    (ha:a≤n+1) (hN:n+1≤N) (h₂:(2:O)∈maximalIdeal O) :
    let Φ:=tame (specialize h₂ n)
    wrap h ∣ Φ (C (C (counter (n+1) δ))^2*F) -
      Φ (C (C (δ.den:O))^2*(press (beam u (e.both d))*
        (press (beam u x)*press (beam u (reverseBoth x))))) := by
  intro Φ
  obtain ⟨J,hJ,hl⟩:=H₀.layers n ha hN h₂
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1))
  obtain ⟨θ,hθ⟩:∃θ:Pulse.Test (n+1),θ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  obtain ⟨π,hπ⟩:=Ray.positioned hθ
  let A:=harvest h₂ n (beam u (e.both d))
  let P:=harvest h₂ n (beam u x)
  let Q:=harvest h₂ n (beam u (reverseBoth x))
  have he:∀η:Pulse.Test h,
      π (specialize h₂ n (C (counter (n+1) δ))) ^ 2*hear π η J =
      π (specialize h₂ n (C (δ.den:O))) ^ 2*(hear π η A * (hear π η P * hear π η Q)):=by
    intro η
    unfold A P Q
    rw [scalar_read h₂ hπ,scalar_read h₂ hπ,hear_facet h₂ hπ,
      hear_facet h₂ hπ,hear_facet h₂ hπ]
    exact two_reads hψ u e d hd x (Y (n+1)) H hθ η ((hl θ hθ hπ).1 η)
  unfold Φ
  simp only [map_mul,map_pow,extend_scalar,tame_stamp,hJ]
  exact align hπ.1 _ _ J A P Q he

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
