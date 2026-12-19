import ReciprocalSums.ModularForms.CrossHRealized
import ReciprocalSums.Descent.SplitPrimes.Lift

/-! Compression of the common image ideal for two opposite
characters on the very same fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair.Ray (extend backwards)
namespace Ray
variable {n:ℕ}
variable {χ:Quad ℚ} {p q N:ℕ} {α β:ℚ} {M:Model} {W:Type} [Field W] [NumberField W]
    [Fact p.Prime] [Fact q.Prime] {X:WithEis W p N q} {ιc:AA→+*ℂ}

open ReciprocalSums.OnePlace in
theorem compressed (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (h:Realized χ α β M X ιc)
    (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (hr:Reversed ψ) (hs:Function.Surjective ψ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      let b := fun g => (2:ℤ_[2])^d*(u.val*(ψ g).toAdd)
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+d),
        let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
        (∀v,AbelianAt χ (Y v)) ∧
        ∀ (F:Type) [Field F] [CharZero F] [IsAlgClosed F] (θ:AddChar (ZMod (2^n)) F),
        θ.IsPrimitive → ∃ η:AddChar (ZMod (2^(n+d))) F, η.IsPrimitive ∧
            (∀x:ℤ_[2],η (red (n+d) (2^d*(u.val*x)))=θ (red n x)) ∧
            let v := sum η (coord a) Y
            let w := sum η⁻¹ (coord a) Y
            v≠0 ∧ w≠0 ∧ ∀g:cutGroup χ,
              onTensor F α β g v=θ⁻¹ (shave n (ψ g)).toAdd • v ∧
              onTensor F α β g w=θ (shave n (ψ g)).toAdd • w := by
  obtain ⟨a,ha,d,u,hl,k,hk⟩ := synchronized ho hχ h ψ hr hs
  refine ⟨a,ha,d,u,hl,k+2,?_⟩
  intro n hn
  let LR (t:ℕ) : Prop := ∃ D:Fibre X.S.e X.o t,
      let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
      (∀v,AbelianAt χ (Y v)) ∧
      ∀ (F:Type) [Field F] [CharZero F] (η:AddChar (ZMod (2^t)) F),
      η.IsPrimitive → let v := sum η (coord a) Y
      v≠0 ∧ ∀g:cutGroup χ,onTensor F α β g v=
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

end Ray
end ReciprocalSums.CrossPrime.Triad
