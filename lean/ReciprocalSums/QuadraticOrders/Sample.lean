import ReciprocalSums.QuadraticOrders.Sequence
import ReciprocalSums.QuadraticOrders.OrderCut
import ReciprocalSums.Diophantine.QuadraticData

/-! For the very same quadratic companion used in the actual Selmer
    argument, choose the entire infinite family of transverse primes. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.TameSymbols ReciprocalSums.QuadraticOrders Filter ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.TateModule
open NumberField ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData actual_quadratic_data)
open scoped Classical Pointwise Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem cut_base (hχ : Cuts (-(d:ℚ)) χ) {x : ZI} (hx : x^2= -(d:ZI)) :
    base x=cutGroup χ := by
  have e : (x:AA)^2=ι ℚ (-(d:ℚ)) := by
    have he := congrArg (algebraMap ZI AA) hx
    rw [map_pow,map_neg,map_natCast] at he
    rw [map_neg,map_natCast]
    exact he
  have hn : (x:AA)≠0 := by
    intro h
    apply hχ.ne
    apply (ι ℚ).injective
    rw [←e,h,map_zero]
    ring
  ext σ
  change σ • x=x ↔ χ σ=1
  constructor
  · intro hs
    have hh : σ (x:AA)=(x:AA) := congrArg (fun z : ZI => (z:AA)) hs
    apply sign_inj AA
    apply mul_right_cancel₀ hn
    rw [←hχ.action e,hh,sign_one,one_mul]
  intro hs
  apply RingOfIntegers.ext
  change σ (x:AA)=(x:AA)
  rw [hχ.action e,hs,sign_one,one_mul]

def CutAuxiliary (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let A := 𝓞 (cutField χ)
  ∃ δ ω : A, δ^2= -(d:A) ∧ 2*ω=1+δ ∧
    base (algebraMap A ZI δ)=cutGroup χ ∧ Auxiliary s (algebraMap A ZI) δ ω S

theorem cut_auxiliary (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (h7 : 7<d) (hs : ∀ q ∈ S, Tested d q) :
    CutAuxiliary s hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨z,hz⟩ := cut_root hχ
  obtain ⟨δ,ω,_,hδ,hω⟩ := integral_pair (by omega : d%4=3) hz
  refine ⟨δ,ω,hδ,hω,cut_base hχ ?_,auxiliary_exists s _ hd hm h7 hδ hω hs⟩
  rw [←map_pow,hδ,map_neg,map_natCast]

theorem sample_auxiliary (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ CutAuxiliary s hχ S := by
  let U := max (max T 7) (S.sup id)
  obtain ⟨d,hd,χ,hc⟩ := actual_quadratic_data s U
  obtain ⟨hu,hm,hc,hl,hχ,hs⟩ := hc
  have ht : T ≤ U := (le_max_left T 7).trans (le_max_left _ _)
  have h7 : 7<d := ((le_max_right T 7).trans (le_max_left _ _)).trans_lt hu
  have ha : ∀ q ∈ S, Tested d q := by
    intro q hq
    have hq' : q ≤ S.sup id := Finset.le_sup (f:=id) hq
    exact ⟨(hS q hq).1,(hS q hq).2,((hq'.trans (le_max_right _ _)).trans_lt hu).ne⟩
  exact ⟨d,hd,χ,⟨ht.trans_lt hu,hm,hc,fun q _ hq => hl q (hq.trans ht),hχ,hs⟩,
    hχ,h7,cut_auxiliary s hχ hd.out hm h7 ha⟩

end ReciprocalSums.Primary
