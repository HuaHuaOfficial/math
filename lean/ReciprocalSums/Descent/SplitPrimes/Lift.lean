import ReciprocalSums.CMForms.CMReversal

/-! Compress the actual image ideal 2^d·u of the geometric
character. Both orientations are evaluated on one fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.QuadraticOrders NumberField QSeries.Quay
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical TensorProduct
variable {F:Type} [Field F] {n:ℕ}

theorem deep_root (hn:n≠0) {θ:AddChar (ZMod (2^n)) F} (hθ:θ.IsPrimitive)
    (d:ℕ) (u:ℤ_[2]ˣ) {ζ:F} (hζ:ζ^(2^d)=θ (red n (↑(u⁻¹):ℤ_[2]))) :
    IsPrimitiveRoot ζ (2^(n+d)) := by
  have ha : IsUnit (red n (↑(u⁻¹):ℤ_[2])) := (u⁻¹).isUnit.map (red n)
  have order (k:ℕ) : ζ^(2^d*k)=1 ↔ 2^n∣k := by
    rw [pow_mul,hζ,←AddChar.map_nsmul_eq_pow,
      AddChar.IsPrimitive.zmod_char_eq_one_iff _ hθ,nsmul_eq_mul,ha.mul_left_eq_zero,
      CharP.cast_eq_zero_iff _ (2^n)]
  have hp : ζ^(2^(n+d))=1 := by
    rw [add_comm,pow_add]
    exact (order _).mpr dvd_rfl
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hp)
  have htop : j=n+d := by
    by_contra h
    have hsmall : (2:ℕ)^n ∣ 2^(n-1) := by
      apply (order _).mp
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [he,←pow_add]
      exact pow_dvd_pow _ (by omega)
    exact (Nat.le_of_dvd (by positivity) hsmall).not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [←htop,←he]
  exact IsPrimitiveRoot.orderOf ζ

theorem extend (hn:n≠0) {θ:AddChar (ZMod (2^n)) F} (hθ:θ.IsPrimitive)
    (d:ℕ) (u:ℤ_[2]ˣ) {ζ:F} (hζ:ζ^(2^d)=θ (red n (↑(u⁻¹):ℤ_[2]))) :
    ∃ η:AddChar (ZMod (2^(n+d))) F, η.IsPrimitive ∧
      ∀x:ℤ_[2],η (red (n+d) (2^d*(u.val*x)))=θ (red n x) := by
  have h := deep_root hn hθ d u hζ
  refine ⟨AddChar.zmodChar _ h.pow_eq_one,
    AddChar.zmodChar_primitive_of_primitive_root _ h, ?_⟩
  intro x
  let i := (red (n+d) (u.val*x)).val
  have hL : (i:ZMod (2^(n+d)))=red (n+d) (u.val*x) := ZMod.natCast_zmod_val _
  have hS : (i:ZMod (2^n))=red n (u.val*x) := by
    rw [show (i:ZMod (2^n))=ZMod.cast (red (n+d) (u.val*x)) from (ZMod.cast_eq_val _).symm]
    exact PadicInt.cast_toZModPow n (n+d) (by omega) _
  have he : red (n+d) (2^d*(u.val*x)) = ((2^d*i:ℕ):ZMod (2^(n+d))) := by
    rw [map_mul,map_pow,map_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hL]
  rw [he,AddChar.zmodChar_apply',pow_mul,hζ,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,hS,
    ←map_mul,mul_comm (u.val*x),←mul_assoc,Units.inv_mul,one_mul]

theorem backwards {θ:AddChar (ZMod (2^n)) F} (h:θ.IsPrimitive) : (θ⁻¹).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x hx
  rw [AddChar.inv_apply',inv_eq_one] at hx
  exact (AddChar.IsPrimitive.zmod_char_eq_one_iff _ h _).mp hx

variable {χ:Quad ℚ} {p q N:ℕ} {m:ℚ} {M:Model} {W:Type} [Field W] [NumberField W]
    [Fact p.Prime] [Fact q.Prime] {X:WithEis W p N q} {ιc:AA→+*ℂ}

open ReciprocalSums.OnePlace in
theorem compressed (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (h:Realized χ m M X ιc)
    (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (hr:Reversed ψ) (hs:Function.Surjective ψ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      let b := fun g => (2:ℤ_[2])^d*(u.val*(ψ g).toAdd)
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+d),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        (∀v,AbelianAt χ (Y v)) ∧
        ∀ (F:Type) [Field F] [CharZero F] [IsAlgClosed F] (θ:AddChar (ZMod (2^n)) F),
        θ.IsPrimitive → ∃ η:AddChar (ZMod (2^(n+d))) F, η.IsPrimitive ∧
            (∀x:ℤ_[2],η (red (n+d) (2^d*(u.val*x)))=θ (red n x)) ∧
            let v := sum η (coord a) Y
            let w := sum η⁻¹ (coord a) Y
            v≠0 ∧ w≠0 ∧ ∀g:cutGroup χ,
              onTensor F m g v=θ⁻¹ (shave n (ψ g)).toAdd • v ∧
              onTensor F m g w=θ (shave n (ψ g)).toAdd • w := by
  obtain ⟨a,ha,d,u,hl,k,hk⟩ := synchronized ho hχ h ψ hr hs
  refine ⟨a,ha,d,u,hl,k+2,?_⟩
  intro n hn
  let LR (t:ℕ) : Prop := ∃ D:Fibre X.S.e X.o t,
      let Y := read ιc M m ∘ D.genuine X.πN X.R
      (∀v,AbelianAt χ (Y v)) ∧
      ∀ (F:Type) [Field F] [CharZero F] (η:AddChar (ZMod (2^t)) F),
      η.IsPrimitive → let v := sum η (coord a) Y
      v≠0 ∧ ∀g:cutGroup χ,onTensor F m g v=
        η (-(red t ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd)))) • v
  have step : LR (n+d) := by
    have hh : LR (n+d-2+2) := hk (n+d-2) (by omega)
    exact (congrArg LR (show n+d-2+2=n+d by omega)).mp hh
  obtain ⟨D,hD,hY⟩ := step
  refine ⟨D,hD,?_⟩
  intro E _ _ _ θ hθ
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (θ (red n (↑(u⁻¹):ℤ_[2]))) (show 0<2^d by positivity)
  obtain ⟨η,hη,he⟩ := extend (by omega) hθ d u hζ
  obtain ⟨hv,ev⟩ := hY E η hη
  obtain ⟨hw,ew⟩ := hY E η⁻¹ (backwards hη)
  have hcut (g:cutGroup χ) : (shave n (ψ g)).toAdd = red n (ψ g).toAdd := rfl
  refine ⟨η,hη,he,hv,hw,fun g=>⟨?_,?_⟩⟩
  · simpa only [hcut,AddChar.map_neg_eq_inv,he,AddChar.inv_apply'] using ev g
  · simpa only [hcut,AddChar.inv_apply,neg_neg,he] using ew g

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
