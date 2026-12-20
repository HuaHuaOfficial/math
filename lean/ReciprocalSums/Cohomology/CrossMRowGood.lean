import ReciprocalSums.LevelStructures.CrossKReduction
import ReciprocalSums.LevelStructures.CrossKSupport

/-! A single threshold on the *two* parameters of the actual equation.
No coordinate rescaling or uniform hypothesis on a one-parameter family. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ ι emb_zero)
open ReciprocalSums.Frobenius
open ReciprocalSums.EllipticCurves.Good (Inertia rat_place)
open scoped Classical
variable {α β:ℚ}

theorem fix_tors_large (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∃L₀:ℕ, ∀ q:ℕ, ∀[Fact q.Prime], L₀<q → ∀g:GI, AtInertia q g →
      ∀e:ℕ, ∀P:Geom α β, (2:ℕ)^e • P=0 → G5.CTSk.act (stable α β) g P=P := by
  refine ⟨max (Series.cover α β) (max α.den β.den),?_⟩
  intro q hq h g hg e P hP
  obtain ⟨hc,hden⟩:=max_lt_iff.mp h
  obtain ⟨Q,hQ,hchar,hi⟩:=hg
  let k:=FractionRing (ZI ⧸ Q)
  let : DecidableEq k := fun a b => Classical.propDecidable (a=b)
  let : CharP k q := IsFractionRing.charP (ZI ⧸ Q) q
  let ρ:ZI→+*k := (algebraMap (ZI ⧸ Q) k).comp (Ideal.Quotient.mk Q)
  have hi' : Inertia ρ g := fun x=>congrArg (algebraMap (ZI ⧸ Q) k) (hi x)
  have ho:=Nat.not_dvd_of_pos_of_lt (Series.cover_pos hα hm hl) hc
  have he:=good_fiber k (Series.away (p:=q) hα hm hl ho).1
  have hx:=rat_place (m:=α) (ℓ:=q) ρ (max_lt_iff.mp hden).1
  have hy:=rat_place (m:=β) (ℓ:=q) ρ (max_lt_iff.mp hden).2
  have hu:=emb_zero hα
  have hv:=emb_zero hm
  have hw:ι ℚ α≠ι ℚ β:=(ι ℚ).injective.ne hl
  have hd:=delta_ne hu hv hw
  obtain ⟨f,hf⟩:=specialization (ℓ:=q) hx hy hd he (halve hu hv hw)
  apply sub_eq_zero.mp
  apply (exact_two hx hy hd he hf).inj_tors e
  · change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) g P-P)=0
    rw [nsmul_sub,←map_nsmul,hP,map_zero,sub_zero]
  rw [map_sub,inertia_eq hf hi',sub_self]

end ReciprocalSums.CrossPrime.Triad.Weave
end
