import ReciprocalSums.DescentCohomology.CTDovetail

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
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


variable {l:O}
theorem disk_clear (l:O) (n:ℕ) (δ:ℚ) :
    Tate.incl (l*counter n δ)=Tate.incl (δ.den:O)*(Tate.incl l*fee n δ) := by
  rw [map_mul,counter_clear,mul_left_comm]

theorem disk_two {c:Oˣ} {ψ:AddChar (Tate.R (n+1)) K₂} (hψ:ψ.IsPrimitive)
    (u:Oˣ) (e:Corrects g v r) (d:I (n+1)×I h) (hd:(2:ℕ)^h • d=0)
    (x:I (n+1)×I h→O) (Y:Pulse.Test (n+1)→Pulse.Test h→K₂)
    (H:∀(θ:Pulse.Test (n+1)) (η:Pulse.Test h),θ.IsPrimitive →
      (Tate.incl l*fee (n+1) δ) * Y θ η =
        Pulse.phase c ψ θ*(phase g (v h) (2^h) (Pulse.duplex θ η d)*facet x θ η))
    {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive) (η:Pulse.Test h)
    {b:K₂} (hv:(2:K₂)^(n+1+2)*b=
      Y (inverseTest u θ) η*Y (inverseTest u θ)⁻¹ η⁻¹) :
    Tate.incl (l*counter (n+1) δ)^2*b =
      Tate.incl (δ.den:O)^2*(facet (beam u (e.both d)) θ η*
        (facet (beam u x) θ η * facet (beam u (reverseBoth x)) θ η)) := by
  have hp:=primitive_test u ht
  have hg:=Pulse.phase_pair c (Nat.succ_pos n) hψ hp
  rw [disk_clear,mul_pow,mul_assoc,facet_beam,facet_beam,facet_beam,
    facet_reverse,e.both_phase d hd]
  apply congrArg (Tate.incl (δ.den:O)^2*·)
  apply mul_left_cancel₀ (pow_ne_zero (n+1+2) (show (2:K₂)≠0 by norm_num))
  calc
    _=((Tate.incl l*fee (n+1) δ)*Y (inverseTest u θ) η)*((Tate.incl l*fee (n+1) δ)*Y (inverseTest u θ)⁻¹ η⁻¹) := by
      rw [mul_left_comm,hv]
      ring
    _=_ := by
      rw [H _ _ hp,H _ _ (prim_inverse hp),←Pulse.duplex_inv,AddChar.inv_apply',←hg]
      ring

theorem disk_fit {c:Oˣ} {ψ:AddChar (Tate.R (n+1)) K₂} (hψ:ψ.IsPrimitive)
    (u:Oˣ) (e:Corrects g v r) (d:I (n+1)×I h) (hd:(2:ℕ)^h • d=0)
    (x:I (n+1)×I h→O) (Y:∀j:ℕ,Pulse.Test j→Pulse.Test h→K₂)
    (H:∀(θ:Pulse.Test (n+1)) (η:Pulse.Test h),θ.IsPrimitive →
      (Tate.incl l*fee (n+1) δ) * Y (n+1) θ η =
        Pulse.phase c ψ θ*(phase g (v h) (2^h) (Pulse.duplex θ η d)*facet x θ η))
    (H₀:SheetAt a N h Z (fun j θ η=>Pulse.mixedProduct Y j (inverseTest u θ) η) F)
    (ha:a≤n+1) (hN:n+1≤N) (h₂:(2:O)∈maximalIdeal O) :
    let Φ:=tame (specialize h₂ n)
    wrap h ∣ Φ (C (C (l*counter (n+1) δ))^2*F) -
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
      π (specialize h₂ n (C (l*counter (n+1) δ))) ^ 2*hear π η J =
      π (specialize h₂ n (C (δ.den:O))) ^ 2*(hear π η A * (hear π η P * hear π η Q)):=by
    intro η
    unfold A P Q
    rw [scalar_read h₂ hπ,scalar_read h₂ hπ,hear_facet h₂ hπ,
      hear_facet h₂ hπ,hear_facet h₂ hπ]
    exact disk_two (l:=l) (δ:=δ) hψ u e d hd x (Y (n+1)) H hθ η ((hl θ hθ hπ).1 η)
  unfold Φ
  simp only [map_mul (tame (specialize h₂ n)),map_pow (tame (specialize h₂ n)),
    extend_scalar,tame_stamp,hJ]
  exact align hπ.1 (specialize h₂ n (C (l*counter (n+1) δ)))
    (specialize h₂ n (C (δ.den:O))) J A P Q he


end ReciprocalSums.CrossDyad.Node
end
