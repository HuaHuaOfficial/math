import ReciprocalSums.DescentCohomology.CTFace
import ReciprocalSums.DescentCohomology.CTFrequency

/-!
# One coordinate change on the entire signed table
The angular coordinate on the geometric disk is an actual dyadic
unit times the arithmetic coordinate. Change the first address,
leaving the second one, the chosen embedding and the bare center
fixed. This is a permutation, not an averaging or separate sampling.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open AxisPair.Ray AxisPair.Pulse ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.OnePlace IsLocalRing
open scoped Classical
local notation "O" => ℤ_[2]
local notation "K₂" => ℂ_[2]
variable {n N k h d:ℕ}

def inverseTest (u:Oˣ) (θ:Test n) : Test n where
  toFun x:=θ (red n (↑u⁻¹:O)*x)
  map_zero_eq_one':=by simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' x y:=by rw [mul_add,AddChar.map_add_eq_mul]

theorem primitive_test (u:Oˣ) {θ:Test n} (hp:θ.IsPrimitive) :
    (inverseTest u θ).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x hx
  have he:= (AddChar.IsPrimitive.zmod_char_eq_one_iff _ hp _).mp
    (show θ (red n (↑u⁻¹:O)*x)=1 from hx)
  have hh:=congrArg (red n u.val*·) he
  rwa [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul,mul_zero] at hh

theorem inverse_test (u:Oˣ) (θ:Test n) :
    Down 0 n u (inverseTest u θ) θ := by
  intro x
  change θ (red n (↑u⁻¹:O)*red n ((2:O)^0*(u.val*x)))=_
  rw [pow_zero,one_mul,←map_mul,←mul_assoc,Units.inv_mul,one_mul]

def relabel (N h:ℕ) (u:Oˣ) : Equiv.Perm (Joint N h) where
  toFun x:=(red N (↑u⁻¹:O)*x.1,x.2)
  invFun x:=(red N u.val*x.1,x.2)
  left_inv x:=by
    simp only [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]
  right_inv x:=by
    simp only [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]

theorem change_centers (u:Oˣ) (Z:Joint N h→O) (η:Test h) :
    centre η (Tate.incl ∘ (Z ∘ (relabel N h u).symm))=centre η (Tate.incl ∘ Z) := by
  unfold centre
  rw [←Equiv.sum_comp (relabel N h u)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem change_shells (u:Oˣ) (Z:Joint N h→O) (hn:n≤N) (θ:Test n) (η:Test h) :
    shell hn θ η (Tate.incl ∘ (Z ∘ (relabel N h u).symm))=
      shell hn (inverseTest u θ) η (Tate.incl ∘ Z) := by
  unfold shell
  rw [←Equiv.sum_comp (relabel N h u)]
  refine Finset.sum_congr rfl fun x _=>?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  let q:=ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2^n))
  have he:q (red N (↑u⁻¹:O))=red n (↑u⁻¹:O):=by
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n N hn) _
  change θ (q (red N (↑u⁻¹:O)*x.1))*η x.2*Tate.incl (Z x)=
    θ (red n (↑u⁻¹:O)*q x.1)*η x.2*Tate.incl (Z x)
  rw [map_mul,he]

theorem rotated_sheet (u:Oˣ)
    {Z:Test h→K₂} {Y:∀n,Test n→Test h→K₂} (H:FiniteSheet k N h Z Y) :
    FiniteSheet k N h Z (fun n θ η=>Y n (inverseTest u θ) η) := by
  obtain ⟨c,hc,hs⟩:=H
  refine ⟨c ∘ (relabel N h u).symm,fun η=>(change_centers u c η).trans (hc η),?_⟩
  intro n h₀ hn θ η hp
  rw [change_shells]
  exact hs n h₀ hn _ η (primitive_test u hp)

theorem rotated_bit (u:Oˣ)
    {Z:Test h→K₂} {Y:∀n,Test n→Test h→K₂} {R:Sheet O}
    (H:SheetAt k N h Z (fun n θ η=>Y n (inverseTest u θ) η) R)
    (hk:k≤n+1) (hq:n+1≤N) (ht:d+16<2^n)
    {z:ReciprocalSums.OnePlace.Dyadic} (h4:shave 3 z=Multiplicative.ofAdd 4)
    {l:ℤ} (he:(2:ℤ)∣l)
    {θ:Test (n+1)} (hp:θ.IsPrimitive)
    {π:RootRing O n→+*K₂} (hπ:Positioned π θ)
    {B:PowerSeries O} (hb:edgeOrder B=d)
    (hv:Y (n+1) (inverseTest u θ) 0=(2:K₂)^((n+1)+2)*
       (factor l (inverseTest u θ (red (n+1) (u.val*z.toAdd)))^2*
          π (specialize (two_mem two_adic_irreducible) n B))) :
    edgeOrder (edge R)=↑(d+16:ℕ) := by
  let h₂:=two_mem two_adic_irreducible
  have hn:3≤n+1:=by
    by_contra! hh
    have h:2^n≤(2:ℕ)^2:=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ReciprocalSums.DescentCohomology.Seed.detect (a:=(l:O)) h₂ hπ.1 hπ.2.2.symm hn ht h4 ?_ isUnit_one hb ?_
  · obtain ⟨y,hy⟩:=he
    rw [hy,Int.cast_mul,Int.cast_ofNat,map_mul,(residue_eq_zero_iff _).mpr h₂,zero_mul]
  have hu:=inverse_test u θ z.toAdd
  rw [pow_zero,one_mul] at hu
  have hs:θ (red (n+1) z.toAdd)=θ (shave (n+1) z).toAdd:=rfl
  rw [hu,hs] at hv
  obtain ⟨v,_,hf⟩:=H.layers n hk hq h₂
  have hh:=mul_left_cancel₀ (show (2:K₂)^((n+1)+2)≠0 from pow_ne_zero _ (by norm_num : (2:K₂)≠0))
    (((hf θ hp hπ).2).trans hv)
  rw [map_one,map_one,one_mul,map_intCast,map_intCast,map_intCast]
  exact hh

end ReciprocalSums.DescentCohomology.Ink
end
